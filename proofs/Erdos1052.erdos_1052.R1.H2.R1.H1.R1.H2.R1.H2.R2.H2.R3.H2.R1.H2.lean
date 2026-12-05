import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H2_R1

/-!
Unconditional closure (`A = 0`) of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R3.H2.R1.H2`
(`q = 23`, `3 ∣ a`, `13 ∣ 2 ^ a + 1`, `7 ∣ n`).

The kernel-checked window search and membership lemmas are adapted from `@aroth01`
(`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1`) and `PR #54852`
(`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1`), extended to the
closed prime set `{13, 313}` (`13` closed via `S4` from `13 ∣ 2 ^ a + 1`, `313` closed via `S8`
from `313 ∣ 1 + 5 ^ 4`), with unboxed 57-bit scalar word tables and limb-stream `hsearch`
refuting initial state `St P [3, 7, 13, 23, 79, 157, 313] [2, 5, 11, 17] 19`.
-/

namespace OMA.FiveFrontierR3H2R1H2

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

private def hintShiftWord (i : ℕ) : ℕ :=
  bif Nat.blt i 264 then
    bif Nat.blt i 128 then
      bif Nat.blt i 64 then
        bif Nat.blt i 32 then
          bif Nat.blt i 16 then
            bif Nat.blt i 8 then
              4399392882945
            else
              30786325577856
          else
            bif Nat.blt i 24 then
              1610613120
            else
              602532376215810
        else
          bif Nat.blt i 48 then
            bif Nat.blt i 40 then
              1125934541307908
            else
              1134730376413440
          else
            bif Nat.blt i 56 then
              2251800086315008
            else
              567347999932802
      else
        bif Nat.blt i 96 then
          bif Nat.blt i 80 then
            bif Nat.blt i 72 then
              1125901257441280
            else
              1126037349990912
          else
            bif Nat.blt i 88 then
              1688850934088195
            else
              1139094046425346
        else
          bif Nat.blt i 112 then
            bif Nat.blt i 104 then
              2251800082120712
            else
              4398583382023
          else
            bif Nat.blt i 120 then
              562949953454208
            else
              13194412179712
    else
      bif Nat.blt i 192 then
        bif Nat.blt i 160 then
          bif Nat.blt i 144 then
            bif Nat.blt i 136 then
              68719525890
            else
              26491899346944
          else
            bif Nat.blt i 152 then
              1125899906843136
            else
              1126346583442050
        else
          bif Nat.blt i 176 then
            bif Nat.blt i 168 then
              628920655314944
            else
              12615938
          else
            bif Nat.blt i 184 then
              3949514492739840
            else
              562949955518851
      else
        bif Nat.blt i 224 then
          bif Nat.blt i 208 then
            bif Nat.blt i 200 then
              1125899908939778
            else
              2296023221272963
          else
            bif Nat.blt i 216 then
              22162299683208
            else
              21990236749828
        else
          bif Nat.blt i 240 then
            bif Nat.blt i 232 then
              2814819023454208
            else
              1125968630513664
          else
            bif Nat.blt i 248 then
              2251868533227520
            else
              bif Nat.blt i 256 then
                1125902861779200
              else
                68719476736
  else
    bif Nat.blt i 392 then
      bif Nat.blt i 328 then
        bif Nat.blt i 296 then
          bif Nat.blt i 280 then
            bif Nat.blt i 272 then
              1161084278997120
            else
              2814750303977474
          else
            bif Nat.blt i 288 then
              4194688
            else
              4501127872768
        else
          bif Nat.blt i 312 then
            bif Nat.blt i 304 then
              35433480834
            else
              2097408
          else
            bif Nat.blt i 320 then
              22093311770625
            else
              1126071705616773
      else
        bif Nat.blt i 360 then
          bif Nat.blt i 344 then
            bif Nat.blt i 336 then
              8796093022592
            else
              34359771138
          else
            bif Nat.blt i 352 then
              103362330624
            else
              1688849860264192
        else
          bif Nat.blt i 376 then
            bif Nat.blt i 368 then
              2819148094636288
            else
              1130298490323072
          else
            bif Nat.blt i 384 then
              17626547912834
            else
              1688850128699392
    else
      bif Nat.blt i 456 then
        bif Nat.blt i 424 then
          bif Nat.blt i 408 then
            bif Nat.blt i 400 then
              13194680598784
            else
              68723671424
          else
            bif Nat.blt i 416 then
              4503599895838722
            else
              8864816693888
        else
          bif Nat.blt i 440 then
            bif Nat.blt i 432 then
              8796361474177
            else
              536870912
          else
            bif Nat.blt i 448 then
              34368126977
            else
              13195213291904
      else
        bif Nat.blt i 488 then
          bif Nat.blt i 472 then
            bif Nat.blt i 464 then
              4468376617472
            else
              33408
          else
            bif Nat.blt i 480 then
              8796093022464
            else
              13572096688256
        else
          bif Nat.blt i 504 then
            bif Nat.blt i 496 then
              1719636726906883
            else
              547356672
          else
            bif Nat.blt i 512 then
              567554972058114
            else
              bif Nat.blt i 520 then
                4194306
              else
                0

private def shiftPow (r : ℕ) : ℕ :=
  bif Nat.blt r 4 then
    bif Nat.blt r 2 then
      bif r == 0 then 1 else 128
    else
      bif r == 2 then 16384 else 2097152
  else
    bif Nat.blt r 6 then
      bif r == 4 then 268435456 else 34359738368
    else
      bif r == 6 then 4398046511104 else 562949953421312

private def hintShift (i : ℕ) : ℕ :=
  (hintShiftWord i / shiftPow (i % 8)) % 128

private def hintDivisorWord (i : ℕ) : ℕ :=
  bif Nat.blt i 798 then
    bif Nat.blt i 399 then
      bif Nat.blt i 198 then
        bif Nat.blt i 99 then
          bif Nat.blt i 48 then
            bif Nat.blt i 24 then
              bif Nat.blt i 12 then
                bif Nat.blt i 6 then
                  bif Nat.blt i 3 then
                    1374392156389
                  else
                    317
                else
                  bif Nat.blt i 9 then
                    5
                  else
                    36979
              else
                bif Nat.blt i 18 then
                  bif Nat.blt i 15 then
                    2621440
                  else
                    5378670592
                else
                  bif Nat.blt i 21 then
                    72878751
                  else
                    101
            else
              bif Nat.blt i 36 then
                bif Nat.blt i 30 then
                  bif Nat.blt i 27 then
                    163056251
                  else
                    1375148179456
                else
                  bif Nat.blt i 33 then
                    31061206106112
                  else
                    827
              else
                bif Nat.blt i 42 then
                  bif Nat.blt i 39 then
                    4589092864
                  else
                    1038763612963283
                else
                  bif Nat.blt i 45 then
                    2621440
                  else
                    302514176
          else
            bif Nat.blt i 72 then
              bif Nat.blt i 60 then
                bif Nat.blt i 54 then
                  bif Nat.blt i 51 then
                    2621440
                  else
                    327929490309503
                else
                  bif Nat.blt i 57 then
                    45904689627141
                  else
                    1385049882629
              else
                bif Nat.blt i 66 then
                  bif Nat.blt i 63 then
                    85458949
                  else
                    2621445
                else
                  bif Nat.blt i 69 then
                    0
                  else
                    164102144
            else
              bif Nat.blt i 84 then
                bif Nat.blt i 78 then
                  bif Nat.blt i 75 then
                    120671401148416
                  else
                    204234284859559
                else
                  bif Nat.blt i 81 then
                    156405755019264
                  else
                    1374552588288
              else
                bif Nat.blt i 90 then
                  bif Nat.blt i 87 then
                    53051561350347
                  else
                    29961691856896
                else
                  bif Nat.blt i 93 then
                    1374484430848
                  else
                    bif Nat.blt i 96 then
                      293
                    else
                      14072931209995117
        else
          bif Nat.blt i 147 then
            bif Nat.blt i 123 then
              bif Nat.blt i 111 then
                bif Nat.blt i 105 then
                  bif Nat.blt i 102 then
                    1374389534720
                  else
                    73942209921024
                else
                  bif Nat.blt i 108 then
                    37658273378361
                  else
                    5280679472922624
              else
                bif Nat.blt i 117 then
                  bif Nat.blt i 114 then
                    62397287497733
                  else
                    2621445
                else
                  bif Nat.blt i 120 then
                    551026688
                  else
                    467018951688192
            else
              bif Nat.blt i 135 then
                bif Nat.blt i 129 then
                  bif Nat.blt i 126 then
                    751304704
                  else
                    643489281344779
                else
                  bif Nat.blt i 132 then
                    23463460864
                  else
                    298319872
              else
                bif Nat.blt i 141 then
                  bif Nat.blt i 138 then
                    1374389534725
                  else
                    87136296501248
                else
                  bif Nat.blt i 144 then
                    1725408621887488
                  else
                    2621440
          else
            bif Nat.blt i 171 then
              bif Nat.blt i 159 then
                bif Nat.blt i 153 then
                  bif Nat.blt i 150 then
                    78118912
                  else
                    4421
                else
                  bif Nat.blt i 156 then
                    68681728
                  else
                    1374389534725
              else
                bif Nat.blt i 165 then
                  bif Nat.blt i 162 then
                    5
                  else
                    2621440
                else
                  bif Nat.blt i 168 then
                    1374392156160
                  else
                    86261629191
            else
              bif Nat.blt i 183 then
                bif Nat.blt i 177 then
                  bif Nat.blt i 174 then
                    0
                  else
                    1374389534847
                else
                  bif Nat.blt i 180 then
                    0
                  else
                    92633857261568
              else
                bif Nat.blt i 189 then
                  bif Nat.blt i 186 then
                    1447
                  else
                    1377284128768
                else
                  bif Nat.blt i 192 then
                    251134391
                  else
                    bif Nat.blt i 195 then
                      0
                    else
                      1396512915456
      else
        bif Nat.blt i 297 then
          bif Nat.blt i 246 then
            bif Nat.blt i 222 then
              bif Nat.blt i 210 then
                bif Nat.blt i 204 then
                  bif Nat.blt i 201 then
                    2621445
                  else
                    0
                else
                  bif Nat.blt i 207 then
                    2621577
                  else
                    0
              else
                bif Nat.blt i 216 then
                  bif Nat.blt i 213 then
                    1374629134341
                  else
                    109126531680447
                else
                  bif Nat.blt i 219 then
                    1374392156160
                  else
                    1374389534720
            else
              bif Nat.blt i 234 then
                bif Nat.blt i 228 then
                  bif Nat.blt i 225 then
                    43155831390639
                  else
                    0
                else
                  bif Nat.blt i 231 then
                    185080535
                  else
                    343322643660949
              else
                bif Nat.blt i 240 then
                  bif Nat.blt i 237 then
                    2621440
                  else
                    1199292390310067
                else
                  bif Nat.blt i 243 then
                    1374389535807
                  else
                    95932392187593
          else
            bif Nat.blt i 270 then
              bif Nat.blt i 258 then
                bif Nat.blt i 252 then
                  bif Nat.blt i 249 then
                    54005247
                  else
                    5
                else
                  bif Nat.blt i 255 then
                    1374889181184
                  else
                    475529707
              else
                bif Nat.blt i 264 then
                  bif Nat.blt i 261 then
                    120064641
                  else
                    846349075482059
                else
                  bif Nat.blt i 267 then
                    38208029065221
                  else
                    3051880453
            else
              bif Nat.blt i 282 then
                bif Nat.blt i 276 then
                  bif Nat.blt i 273 then
                    2621440
                  else
                    893628075474944
                else
                  bif Nat.blt i 279 then
                    28312478417837
                  else
                    462946683
              else
                bif Nat.blt i 288 then
                  bif Nat.blt i 285 then
                    1376884624391
                  else
                    176685056
                else
                  bif Nat.blt i 291 then
                    1103
                  else
                    bif Nat.blt i 294 then
                      2894739240648704
                    else
                      2610515484868613
        else
          bif Nat.blt i 348 then
            bif Nat.blt i 321 then
              bif Nat.blt i 309 then
                bif Nat.blt i 303 then
                  bif Nat.blt i 300 then
                    5
                  else
                    0
                else
                  bif Nat.blt i 306 then
                    1374389534720
                  else
                    18307612779
              else
                bif Nat.blt i 315 then
                  bif Nat.blt i 312 then
                    2111307776
                  else
                    8179417509
                else
                  bif Nat.blt i 318 then
                    1105284825612288
                  else
                    1374474997125
            else
              bif Nat.blt i 333 then
                bif Nat.blt i 327 then
                  bif Nat.blt i 324 then
                    1374389534871
                  else
                    801818857177088
                else
                  bif Nat.blt i 330 then
                    225968128
                  else
                    102529694695424
              else
                bif Nat.blt i 339 then
                  bif Nat.blt i 336 then
                    1374524276741
                  else
                    1375798296581
                else
                  bif Nat.blt i 342 then
                    127
                  else
                    bif Nat.blt i 345 then
                      100880191851917
                    else
                      272414453268480
          else
            bif Nat.blt i 372 then
              bif Nat.blt i 360 then
                bif Nat.blt i 354 then
                  bif Nat.blt i 351 then
                    1374392164271
                  else
                    43155831390309
                else
                  bif Nat.blt i 357 then
                    105278663557120
                  else
                    2621440
              else
                bif Nat.blt i 366 then
                  bif Nat.blt i 363 then
                    1374700437504
                  else
                    3259498496
                else
                  bif Nat.blt i 369 then
                    1374392165849
                  else
                    564324399055215
            else
              bif Nat.blt i 384 then
                bif Nat.blt i 378 then
                  bif Nat.blt i 375 then
                    1374571462661
                  else
                    5
                else
                  bif Nat.blt i 381 then
                    66245575573504
                  else
                    261624543
              else
                bif Nat.blt i 390 then
                  bif Nat.blt i 387 then
                    209182089805824
                  else
                    170149424400915
                else
                  bif Nat.blt i 393 then
                    1312292864
                  else
                    bif Nat.blt i 396 then
                      52953477
                    else
                      317
    else
      bif Nat.blt i 597 then
        bif Nat.blt i 498 then
          bif Nat.blt i 447 then
            bif Nat.blt i 423 then
              bif Nat.blt i 411 then
                bif Nat.blt i 405 then
                  bif Nat.blt i 402 then
                    7624720389
                  else
                    417857536
                else
                  bif Nat.blt i 408 then
                    80539226734749
                  else
                    1374931124415
              else
                bif Nat.blt i 417 then
                  bif Nat.blt i 414 then
                    0
                  else
                    2621440
                else
                  bif Nat.blt i 420 then
                    2621445
                  else
                    66245738627077
            else
              bif Nat.blt i 435 then
                bif Nat.blt i 429 then
                  bif Nat.blt i 426 then
                    1374389534725
                  else
                    220725248
                else
                  bif Nat.blt i 432 then
                    2621440
                  else
                    461
              else
                bif Nat.blt i 441 then
                  bif Nat.blt i 438 then
                    164651866260837
                  else
                    1374392156160
                else
                  bif Nat.blt i 444 then
                    262551372797
                  else
                    1374456126447
          else
            bif Nat.blt i 471 then
              bif Nat.blt i 459 then
                bif Nat.blt i 453 then
                  bif Nat.blt i 450 then
                    1374392156165
                  else
                    334526767693824
                else
                  bif Nat.blt i 456 then
                    10581705743
                  else
                    458221867761669
              else
                bif Nat.blt i 465 then
                  bif Nat.blt i 462 then
                    43155926286341
                  else
                    29412073930752
                else
                  bif Nat.blt i 468 then
                    29411936045275
                  else
                    2621823
            else
              bif Nat.blt i 483 then
                bif Nat.blt i 477 then
                  bif Nat.blt i 474 then
                    1174003540557829
                  else
                    2622011
                else
                  bif Nat.blt i 480 then
                    1051
                  else
                    746062107
              else
                bif Nat.blt i 489 then
                  bif Nat.blt i 486 then
                    1374389534720
                  else
                    3290013746331648
                else
                  bif Nat.blt i 492 then
                    1375109382149
                  else
                    bif Nat.blt i 495 then
                      64046718518707
                    else
                      36009226534917
        else
          bif Nat.blt i 546 then
            bif Nat.blt i 522 then
              bif Nat.blt i 510 then
                bif Nat.blt i 504 then
                  bif Nat.blt i 501 then
                    170151381565567
                  else
                    2621571
                else
                  bif Nat.blt i 507 then
                    2054684929
                  else
                    49753004441600
              else
                bif Nat.blt i 516 then
                  bif Nat.blt i 513 then
                    230622563926483
                  else
                    41476052503495515
                else
                  bif Nat.blt i 519 then
                    65696001687552
                  else
                    47121495476404229
            else
              bif Nat.blt i 534 then
                bif Nat.blt i 528 then
                  bif Nat.blt i 525 then
                    1377114259456
                  else
                    29961691856901
                else
                  bif Nat.blt i 531 then
                    2621440
                  else
                    2185004484919409
              else
                bif Nat.blt i 540 then
                  bif Nat.blt i 537 then
                    211381650980864
                  else
                    1483
                else
                  bif Nat.blt i 543 then
                    1374392156160
                  else
                    227016709
          else
            bif Nat.blt i 570 then
              bif Nat.blt i 558 then
                bif Nat.blt i 552 then
                  bif Nat.blt i 549 then
                    106927508422813
                  else
                    2622327
                else
                  bif Nat.blt i 555 then
                    148373504
                  else
                    126353408
              else
                bif Nat.blt i 564 then
                  bif Nat.blt i 561 then
                    2540146864422912
                  else
                    82327299
                else
                  bif Nat.blt i 567 then
                    358088704
                  else
                    1374389534725
            else
              bif Nat.blt i 582 then
                bif Nat.blt i 576 then
                  bif Nat.blt i 573 then
                    438980096557056
                  else
                    0
                else
                  bif Nat.blt i 579 then
                    310337156939776
                  else
                    1374389534720
              else
                bif Nat.blt i 588 then
                  bif Nat.blt i 585 then
                    1376535445611
                  else
                    5
                else
                  bif Nat.blt i 591 then
                    26597
                  else
                    bif Nat.blt i 594 then
                      2180513797
                    else
                      64046552327275
      else
        bif Nat.blt i 696 then
          bif Nat.blt i 645 then
            bif Nat.blt i 621 then
              bif Nat.blt i 609 then
                bif Nat.blt i 603 then
                  bif Nat.blt i 600 then
                    86036784873472
                  else
                    54001669
                else
                  bif Nat.blt i 606 then
                    92634668859939
                  else
                    100880274161887
              else
                bif Nat.blt i 615 then
                  bif Nat.blt i 612 then
                    647
                  else
                    358088817
                else
                  bif Nat.blt i 618 then
                    1374392156160
                  else
                    2621547
            else
              bif Nat.blt i 633 then
                bif Nat.blt i 627 then
                  bif Nat.blt i 624 then
                    29411936043008
                  else
                    128367985164288
                else
                  bif Nat.blt i 630 then
                    29961691857003
                  else
                    1374446687735
              else
                bif Nat.blt i 639 then
                  bif Nat.blt i 636 then
                    2621440
                  else
                    2082749900914791
                else
                  bif Nat.blt i 642 then
                    439877637
                  else
                    849097857171456
          else
            bif Nat.blt i 669 then
              bif Nat.blt i 657 then
                bif Nat.blt i 651 then
                  bif Nat.blt i 648 then
                    52501912486039
                  else
                    354334172250221
                else
                  bif Nat.blt i 654 then
                    2652372997
                  else
                    519569641
              else
                bif Nat.blt i 663 then
                  bif Nat.blt i 660 then
                    2623647
                  else
                    1380046077952
                else
                  bif Nat.blt i 666 then
                    181144540676096
                  else
                    76141182844928
            else
              bif Nat.blt i 681 then
                bif Nat.blt i 675 then
                  bif Nat.blt i 672 then
                    165201622073457
                  else
                    5
                else
                  bif Nat.blt i 678 then
                    660078592
                  else
                    79167488
              else
                bif Nat.blt i 687 then
                  bif Nat.blt i 684 then
                    2148720601202688
                  else
                    8678540393
                else
                  bif Nat.blt i 690 then
                    80539229356032
                  else
                    bif Nat.blt i 693 then
                      209182159011840
                    else
                      1374514839803
        else
          bif Nat.blt i 747 then
            bif Nat.blt i 720 then
              bif Nat.blt i 708 then
                bif Nat.blt i 702 then
                  bif Nat.blt i 699 then
                    274202624
                  else
                    1374389535069
                else
                  bif Nat.blt i 705 then
                    17706778629
                  else
                    554428740927488
              else
                bif Nat.blt i 714 then
                  bif Nat.blt i 711 then
                    41506630533120
                  else
                    31928618585
                else
                  bif Nat.blt i 717 then
                    1374392156160
                  else
                    2621440
            else
              bif Nat.blt i 732 then
                bif Nat.blt i 726 then
                  bif Nat.blt i 723 then
                    2621633
                  else
                    367
                else
                  bif Nat.blt i 729 then
                    106928660807680
                  else
                    54151014252681
              else
                bif Nat.blt i 738 then
                  bif Nat.blt i 735 then
                    0
                  else
                    1174003540557824
                else
                  bif Nat.blt i 741 then
                    1374392156327
                  else
                    bif Nat.blt i 744 then
                      163053568
                    else
                      0
          else
            bif Nat.blt i 771 then
              bif Nat.blt i 759 then
                bif Nat.blt i 753 then
                  bif Nat.blt i 750 then
                    283639808
                  else
                    1358721812267013
                else
                  bif Nat.blt i 756 then
                    100880194471005
                  else
                    1374640668672
              else
                bif Nat.blt i 765 then
                  bif Nat.blt i 762 then
                    5
                  else
                    430733680247337
                else
                  bif Nat.blt i 768 then
                    122159104
                  else
                    145227781
            else
              bif Nat.blt i 783 then
                bif Nat.blt i 777 then
                  bif Nat.blt i 774 then
                    1128792064
                  else
                    5440658686345216
                else
                  bif Nat.blt i 780 then
                    0
                  else
                    5
              else
                bif Nat.blt i 789 then
                  bif Nat.blt i 786 then
                    3971161121619968
                  else
                    1374389535687
                else
                  bif Nat.blt i 792 then
                    1374392156371
                  else
                    bif Nat.blt i 795 then
                      2621440
                    else
                      1374392156160
  else
    bif Nat.blt i 1197 then
      bif Nat.blt i 996 then
        bif Nat.blt i 897 then
          bif Nat.blt i 846 then
            bif Nat.blt i 822 then
              bif Nat.blt i 810 then
                bif Nat.blt i 804 then
                  bif Nat.blt i 801 then
                    1376296370176
                  else
                    0
                else
                  bif Nat.blt i 807 then
                    41506563948544
                  else
                    5
              else
                bif Nat.blt i 816 then
                  bif Nat.blt i 813 then
                    123420274065755
                  else
                    57148881
                else
                  bif Nat.blt i 819 then
                    4010743540219904
                  else
                    49752901156967
            else
              bif Nat.blt i 834 then
                bif Nat.blt i 828 then
                  bif Nat.blt i 825 then
                    1472366903301
                  else
                    29411936068471
                else
                  bif Nat.blt i 831 then
                    1232277656829952
                  else
                    357616156934144
              else
                bif Nat.blt i 840 then
                  bif Nat.blt i 837 then
                    86036784873735
                  else
                    622329856
                else
                  bif Nat.blt i 843 then
                    1374389534725
                  else
                    261619712
          else
            bif Nat.blt i 870 then
              bif Nat.blt i 858 then
                bif Nat.blt i 852 then
                  bif Nat.blt i 849 then
                    3014131712
                  else
                    2621440
                else
                  bif Nat.blt i 855 then
                    1374392156160
                  else
                    80539911979008
              else
                bif Nat.blt i 864 then
                  bif Nat.blt i 861 then
                    3826575524495365
                  else
                    1374389534720
                else
                  bif Nat.blt i 867 then
                    0
                  else
                    12058069143912453
            else
              bif Nat.blt i 882 then
                bif Nat.blt i 876 then
                  bif Nat.blt i 873 then
                    86036787501811
                  else
                    29411938664795
                else
                  bif Nat.blt i 879 then
                    5
                  else
                    449315195
              else
                bif Nat.blt i 888 then
                  bif Nat.blt i 885 then
                    64066911993856
                  else
                    283425361100800
                else
                  bif Nat.blt i 891 then
                    536286799071057
                  else
                    bif Nat.blt i 894 then
                      1374389534725
                    else
                      2621445
        else
          bif Nat.blt i 945 then
            bif Nat.blt i 921 then
              bif Nat.blt i 909 then
                bif Nat.blt i 903 then
                  bif Nat.blt i 900 then
                    298319877
                  else
                    92633942196224
                else
                  bif Nat.blt i 906 then
                    0
                  else
                    1374389534720
              else
                bif Nat.blt i 915 then
                  bif Nat.blt i 912 then
                    1383688831785
                  else
                    1374448801933
                else
                  bif Nat.blt i 918 then
                    2621823
                  else
                    22240097654538240
            else
              bif Nat.blt i 933 then
                bif Nat.blt i 927 then
                  bif Nat.blt i 924 then
                    53051518353408
                  else
                    120680414183773
                else
                  bif Nat.blt i 930 then
                    1414796775260261
                  else
                    59319517189
              else
                bif Nat.blt i 939 then
                  bif Nat.blt i 936 then
                    27762668607981
                  else
                    2621440
                else
                  bif Nat.blt i 942 then
                    0
                  else
                    216330343546880
          else
            bif Nat.blt i 969 then
              bif Nat.blt i 957 then
                bif Nat.blt i 951 then
                  bif Nat.blt i 948 then
                    0
                  else
                    0
                else
                  bif Nat.blt i 954 then
                    27762668601675
                  else
                    97032046379008
              else
                bif Nat.blt i 963 then
                  bif Nat.blt i 960 then
                    1374389536809
                  else
                    74491915403463
                else
                  bif Nat.blt i 966 then
                    166199301
                  else
                    2621445
            else
              bif Nat.blt i 981 then
                bif Nat.blt i 975 then
                  bif Nat.blt i 972 then
                    2621440
                  else
                    2623773
                else
                  bif Nat.blt i 978 then
                    1375327485957
                  else
                    1374392156165
              else
                bif Nat.blt i 987 then
                  bif Nat.blt i 984 then
                    14411
                  else
                    1374389534720
                else
                  bif Nat.blt i 990 then
                    0
                  else
                    bif Nat.blt i 993 then
                      2621445
                    else
                      1374389534725
      else
        bif Nat.blt i 1095 then
          bif Nat.blt i 1044 then
            bif Nat.blt i 1020 then
              bif Nat.blt i 1008 then
                bif Nat.blt i 1002 then
                  bif Nat.blt i 999 then
                    61297915330560
                  else
                    49753023316275
                else
                  bif Nat.blt i 1005 then
                    801818857177311
                  else
                    203134920617673
              else
                bif Nat.blt i 1014 then
                  bif Nat.blt i 1011 then
                    61301563338291
                  else
                    2621445
                else
                  bif Nat.blt i 1017 then
                    1080545054818304
                  else
                    0
            else
              bif Nat.blt i 1032 then
                bif Nat.blt i 1026 then
                  bif Nat.blt i 1023 then
                    102619414725
                  else
                    1374389534725
                else
                  bif Nat.blt i 1029 then
                    29411936043008
                  else
                    587
              else
                bif Nat.blt i 1038 then
                  bif Nat.blt i 1035 then
                    358165912748032
                  else
                    1374389536987
                else
                  bif Nat.blt i 1041 then
                    679773063872512
                  else
                    168501890777088
          else
            bif Nat.blt i 1068 then
              bif Nat.blt i 1056 then
                bif Nat.blt i 1050 then
                  bif Nat.blt i 1047 then
                    1374389534720
                  else
                    29413753749504
                else
                  bif Nat.blt i 1053 then
                    26400129106313221
                  else
                    1374999281664
              else
                bif Nat.blt i 1062 then
                  bif Nat.blt i 1059 then
                    769933017350144
                  else
                    68681728
                else
                  bif Nat.blt i 1065 then
                    804567636267907
                  else
                    119013381
            else
              bif Nat.blt i 1080 then
                bif Nat.blt i 1074 then
                  bif Nat.blt i 1071 then
                    1374389534720
                  else
                    41694055113525
                else
                  bif Nat.blt i 1077 then
                    278451319734385
                  else
                    591921157
              else
                bif Nat.blt i 1086 then
                  bif Nat.blt i 1083 then
                    974991935930373
                  else
                    336150827
                else
                  bif Nat.blt i 1089 then
                    100194389
                  else
                    bif Nat.blt i 1092 then
                      191
                    else
                      1084943098763787
        else
          bif Nat.blt i 1146 then
            bif Nat.blt i 1119 then
              bif Nat.blt i 1107 then
                bif Nat.blt i 1101 then
                  bif Nat.blt i 1098 then
                    1374389534947
                  else
                    5
                else
                  bif Nat.blt i 1104 then
                    56098973
                  else
                    1374392156160
              else
                bif Nat.blt i 1113 then
                  bif Nat.blt i 1110 then
                    1374389534720
                  else
                    95382815637504
                else
                  bif Nat.blt i 1116 then
                    431489029
                  else
                    87136473186405
            else
              bif Nat.blt i 1131 then
                bif Nat.blt i 1125 then
                  bif Nat.blt i 1122 then
                    2457683368607744
                  else
                    34909604806656
                else
                  bif Nat.blt i 1128 then
                    173
                  else
                    70643723272635
              else
                bif Nat.blt i 1137 then
                  bif Nat.blt i 1134 then
                    2621553
                  else
                    102529644363973
                else
                  bif Nat.blt i 1140 then
                    38208031686661
                  else
                    bif Nat.blt i 1143 then
                      1374389534720
                    else
                      1388645449901
          else
            bif Nat.blt i 1170 then
              bif Nat.blt i 1158 then
                bif Nat.blt i 1152 then
                  bif Nat.blt i 1149 then
                    1374392156160
                  else
                    1374389534720
                else
                  bif Nat.blt i 1155 then
                    77790500618240
                  else
                    200802304
              else
                bif Nat.blt i 1164 then
                  bif Nat.blt i 1161 then
                    2639349
                  else
                    1130023075448823
                else
                  bif Nat.blt i 1167 then
                    327929345605632
                  else
                    5
            else
              bif Nat.blt i 1182 then
                bif Nat.blt i 1176 then
                  bif Nat.blt i 1173 then
                    161353331382207
                  else
                    115730242076672
                else
                  bif Nat.blt i 1179 then
                    66245575573685
                  else
                    118472380516751
              else
                bif Nat.blt i 1188 then
                  bif Nat.blt i 1185 then
                    191
                  else
                    3287264889143301
                else
                  bif Nat.blt i 1191 then
                    37658275872773
                  else
                    bif Nat.blt i 1194 then
                      2621440
                    else
                      137164161024139
    else
      bif Nat.blt i 1398 then
        bif Nat.blt i 1296 then
          bif Nat.blt i 1245 then
            bif Nat.blt i 1221 then
              bif Nat.blt i 1209 then
                bif Nat.blt i 1203 then
                  bif Nat.blt i 1200 then
                    2621637
                  else
                    358088927
                else
                  bif Nat.blt i 1206 then
                    321882163773445
                  else
                    420838075531269
              else
                bif Nat.blt i 1215 then
                  bif Nat.blt i 1212 then
                    1073975066624000
                  else
                    34909567057920
                else
                  bif Nat.blt i 1218 then
                    0
                  else
                    2993695287149565
            else
              bif Nat.blt i 1233 then
                bif Nat.blt i 1227 then
                  bif Nat.blt i 1224 then
                    41506566569984
                  else
                    24606795351720037
                else
                  bif Nat.blt i 1230 then
                    1909576901858193
                  else
                    5
              else
                bif Nat.blt i 1239 then
                  bif Nat.blt i 1236 then
                    0
                  else
                    1035481335202979
                else
                  bif Nat.blt i 1242 then
                    278451769049735
                  else
                    1374389534725
          else
            bif Nat.blt i 1269 then
              bif Nat.blt i 1257 then
                bif Nat.blt i 1251 then
                  bif Nat.blt i 1248 then
                    973342668490287
                  else
                    66245676761088
                else
                  bif Nat.blt i 1254 then
                    1370816121929733
                  else
                    20584781874462725
              else
                bif Nat.blt i 1263 then
                  bif Nat.blt i 1260 then
                    139
                  else
                    40956808141083
                else
                  bif Nat.blt i 1266 then
                    90702417
                  else
                    86036842020864
            else
              bif Nat.blt i 1281 then
                bif Nat.blt i 1275 then
                  bif Nat.blt i 1272 then
                    625475584
                  else
                    3250079301
                else
                  bif Nat.blt i 1278 then
                    1374524276736
                  else
                    41517519996363
              else
                bif Nat.blt i 1287 then
                  bif Nat.blt i 1284 then
                    283639808
                  else
                    16601800945696768
                else
                  bif Nat.blt i 1290 then
                    4101505024
                  else
                    bif Nat.blt i 1293 then
                      5429663298486272
                    else
                      192689415389184
        else
          bif Nat.blt i 1347 then
            bif Nat.blt i 1320 then
              bif Nat.blt i 1308 then
                bif Nat.blt i 1302 then
                  bif Nat.blt i 1299 then
                    274053273223173
                  else
                    2621440
                else
                  bif Nat.blt i 1305 then
                    1374794809349
                  else
                    143761145332481
              else
                bif Nat.blt i 1314 then
                  bif Nat.blt i 1311 then
                    1374500159488
                  else
                    985137157
                else
                  bif Nat.blt i 1317 then
                    163
                  else
                    133873212588032
            else
              bif Nat.blt i 1332 then
                bif Nat.blt i 1326 then
                  bif Nat.blt i 1323 then
                    90984587198464
                  else
                    1374389534725
                else
                  bif Nat.blt i 1329 then
                    53051617968128
                  else
                    1376663373565
              else
                bif Nat.blt i 1338 then
                  bif Nat.blt i 1335 then
                    1484719129585
                  else
                    225674761601187
                else
                  bif Nat.blt i 1341 then
                    1374970970117
                  else
                    bif Nat.blt i 1344 then
                      48570564608
                    else
                      1374480236549
          else
            bif Nat.blt i 1371 then
              bif Nat.blt i 1359 then
                bif Nat.blt i 1353 then
                  bif Nat.blt i 1350 then
                    0
                  else
                    3794272256
                else
                  bif Nat.blt i 1356 then
                    0
                  else
                    5
              else
                bif Nat.blt i 1365 then
                  bif Nat.blt i 1362 then
                    2621440
                  else
                    1381420761088
                else
                  bif Nat.blt i 1368 then
                    0
                  else
                    0
            else
              bif Nat.blt i 1383 then
                bif Nat.blt i 1377 then
                  bif Nat.blt i 1374 then
                    2621440
                  else
                    37658275872773
                else
                  bif Nat.blt i 1380 then
                    6689703621296128
                  else
                    57999240986624
              else
                bif Nat.blt i 1389 then
                  bif Nat.blt i 1386 then
                    354317622050816
                  else
                    210240011
                else
                  bif Nat.blt i 1392 then
                    1712214484975616
                  else
                    bif Nat.blt i 1395 then
                      683
                    else
                      85487029059715
      else
        bif Nat.blt i 1497 then
          bif Nat.blt i 1446 then
            bif Nat.blt i 1422 then
              bif Nat.blt i 1410 then
                bif Nat.blt i 1404 then
                  bif Nat.blt i 1401 then
                    876035889430533
                  else
                    459800576
                else
                  bif Nat.blt i 1407 then
                    1374442487808
                  else
                    5117403708522496
              else
                bif Nat.blt i 1416 then
                  bif Nat.blt i 1413 then
                    1392006135813
                  else
                    1374392156160
                else
                  bif Nat.blt i 1419 then
                    2632601
                  else
                    78118912
            else
              bif Nat.blt i 1434 then
                bif Nat.blt i 1428 then
                  bif Nat.blt i 1425 then
                    38208031690909
                  else
                    2161
                else
                  bif Nat.blt i 1431 then
                    1374389534720
                  else
                    1376003817477
              else
                bif Nat.blt i 1440 then
                  bif Nat.blt i 1437 then
                    113
                  else
                    4743568040132608
                else
                  bif Nat.blt i 1443 then
                    5
                  else
                    2626701
          else
            bif Nat.blt i 1470 then
              bif Nat.blt i 1458 then
                bif Nat.blt i 1452 then
                  bif Nat.blt i 1449 then
                    29507777462385
                  else
                    90713607
                else
                  bif Nat.blt i 1455 then
                    1375632621568
                  else
                    2621440
              else
                bif Nat.blt i 1464 then
                  bif Nat.blt i 1461 then
                    5884311353950587
                  else
                    185075387
                else
                  bif Nat.blt i 1467 then
                    40956810756096
                  else
                    1374389536269
            else
              bif Nat.blt i 1482 then
                bif Nat.blt i 1476 then
                  bif Nat.blt i 1473 then
                    364762982514693
                  else
                    3799515136
                else
                  bif Nat.blt i 1479 then
                    5
                  else
                    86067417448867
              else
                bif Nat.blt i 1488 then
                  bif Nat.blt i 1485 then
                    116916229
                  else
                    69383
                else
                  bif Nat.blt i 1491 then
                    1080545253017469
                  else
                    bif Nat.blt i 1494 then
                      192689498226688
                    else
                      1374442487808
        else
          bif Nat.blt i 1548 then
            bif Nat.blt i 1521 then
              bif Nat.blt i 1509 then
                bif Nat.blt i 1503 then
                  bif Nat.blt i 1500 then
                    2621445
                  else
                    2362966021
                else
                  bif Nat.blt i 1506 then
                    233
                  else
                    1384355725751
              else
                bif Nat.blt i 1515 then
                  bif Nat.blt i 1512 then
                    179
                  else
                    1374389534725
                else
                  bif Nat.blt i 1518 then
                    717156459216997
                  else
                    0
            else
              bif Nat.blt i 1533 then
                bif Nat.blt i 1527 then
                  bif Nat.blt i 1524 then
                    1376098193721
                  else
                    331
                else
                  bif Nat.blt i 1530 then
                    1374389534859
                  else
                    363128723865605
              else
                bif Nat.blt i 1539 then
                  bif Nat.blt i 1536 then
                    6451
                  else
                    2622479
                else
                  bif Nat.blt i 1542 then
                    291645590863872
                  else
                    bif Nat.blt i 1545 then
                      1374392156160
                    else
                      1374392156165
          else
            bif Nat.blt i 1572 then
              bif Nat.blt i 1560 then
                bif Nat.blt i 1554 then
                  bif Nat.blt i 1551 then
                    123420182839301
                  else
                    1394081797
                else
                  bif Nat.blt i 1557 then
                    1374389534720
                  else
                    1374514839552
              else
                bif Nat.blt i 1566 then
                  bif Nat.blt i 1563 then
                    792199173
                  else
                    2830630912
                else
                  bif Nat.blt i 1569 then
                    519569413
                  else
                    2621445
            else
              bif Nat.blt i 1584 then
                bif Nat.blt i 1578 then
                  bif Nat.blt i 1575 then
                    80539226734597
                  else
                    1514921263691
                else
                  bif Nat.blt i 1581 then
                    426885443487827
                  else
                    449975133667333
              else
                bif Nat.blt i 1590 then
                  bif Nat.blt i 1587 then
                    6311471621341184
                  else
                    1374442488427
                else
                  bif Nat.blt i 1593 then
                    57999240986624
                  else
                    bif Nat.blt i 1596 then
                      36009005857185
                    else
                      677

private def divPow (r : ℕ) : ℕ :=
  bif r == 0 then 1
  else bif r == 1 then 524288
  else 274877906944

private def hintDivisor (i : ℕ) : ℕ :=
  (hintDivisorWord i / divPow (i % 3)) % 524288

private def divisorHint (v : ℕ) : ℕ :=
  bif v % 3 == 0 then 3
  else bif v % 5 == 0 then 5
  else bif v % 7 == 0 then 7
  else bif v % 11 == 0 then 11
  else bif v % 13 == 0 then 13
  else bif v % 17 == 0 then 17
  else bif v % 19 == 0 then 19
  else bif v % 23 == 0 then 23
  else bif v % 29 == 0 then 29
  else bif v % 31 == 0 then 31
  else bif v % 37 == 0 then 37
  else bif v % 41 == 0 then 41
  else bif v % 43 == 0 then 43
  else bif v % 47 == 0 then 47
  else bif v % 53 == 0 then 53
  else bif v % 59 == 0 then 59
  else bif v % 61 == 0 then 61
  else bif v % 67 == 0 then 67
  else bif v % 71 == 0 then 71
  else bif v % 73 == 0 then 73
  else bif v % 79 == 0 then 79
  else bif v % 83 == 0 then 83
  else bif v % 89 == 0 then 89
  else bif v % 97 == 0 then 97
  else
    let shift := hintShift (v % 521)
    hintDivisor ((v % 1597 + shift * (1 + v / 1597 % 1596)) % 1597)

private def validatesDivisor (v : ℕ) : Bool :=
  let q := divisorHint v
  v % q == 0 && Nat.blt 1 q && Nat.blt q v

/-- Check the compositeness certificate by testing the suggested divisors. -/
def comp (v : ℕ) : Bool :=
  validatesDivisor v

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have hv : validatesDivisor p = false := by
    let q := divisorHint p
    change (p % q == 0 && Nat.blt 1 q && Nat.blt q p) = false
    by_contra hb
    rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq,
      Nat.blt_eq] at hb
    rcases hb with ⟨⟨hd, hq1⟩, hqp⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  exact hv

/-- The open members of `X`: not closed (`13` or `313`), and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => (c != 313 && c != 13) && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y != 313 && y != 13) && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 4).filter (fun j => (5 ^ j * S) % 5 ^ 4 != 0)).flatMap (fun j =>
    (subProdsLe (N / 5 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h313 : c ≠ 313) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h313, h13⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (c != 313 && c != 13) && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && ((c != 313 && c != 13) && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc313 p hp (e ▸ hcp)) (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 5 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 5 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 5 ^ 4 ∣ 5 ^ j * succProd X := fun h2 => by
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega


/-- Map and test each element in one traversal. -/
private def mapIf (f : ℕ → ℕ) (ok : ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let y := f x
    if ok y then y :: mapIf f ok xs else mapIf f ok xs

private theorem mapIf_eq (f : ℕ → ℕ) (ok : ℕ → Bool) (xs : List ℕ) :
    mapIf f ok xs = (xs.map f).filter ok := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapIf, List.map_cons, List.filter_cons, ih]

private theorem ble_eq_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq]
  · have hb : Nat.ble x y = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      exact h (Nat.ble_eq.mp hb)
    simp [hb, h]

/-- Reuse the tail products and retain only the scaled products within the bound. -/
private def fastSubProds (bound : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: cs =>
    let tail := fastSubProds bound cs
    tail ++ mapIf (Nat.mul c) (fun d => Nat.ble d bound) tail

private theorem fastSubProds_eq (bound : ℕ) (xs : List ℕ) :
    fastSubProds bound xs = subProdsLe bound xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp only [fastSubProds, subProdsLe, mapIf_eq, ble_eq_decide, ih]; rfl

private def windowCandidate (radix bound d : ℕ) : ℕ :=
  let w := Nat.mul radix d
  Nat.sub (Nat.mul (Nat.pow 2 (Nat.add (Nat.log2 (Nat.div bound w)) 1)) w) 1

private def inWindow (bound v : ℕ) : Bool :=
  Nat.blt (Nat.add v 1) (Nat.mul 2 bound)

private def fastCandsFor (O : List ℕ) (S N : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: js =>
    let radix := Nat.pow 5 j
    if Nat.mod (Nat.mul radix S) 625 != 0 then
      mapIf (windowCandidate radix N) (inWindow N) (fastSubProds (Nat.div N radix) O) ++
        fastCandsFor O S N js
    else fastCandsFor O S N js

private theorem fastCandsFor_eq (O : List ℕ) (S N : ℕ) (js : List ℕ) :
    fastCandsFor O S N js =
      (((js.filter (fun j => (5 ^ j * S) % 5 ^ 4 != 0)).flatMap (fun j =>
        (subProdsLe (N / 5 ^ j) O).map (windowCandidate (5 ^ j) N))).filter (inWindow N)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : ((5 ^ j * S) % 5 ^ 4 != 0) = true
    · have hj' : (Nat.mod (Nat.mul (Nat.pow 5 j) S) 625 != 0) = true := hj
      simp only [fastCandsFor, hj', if_true, fastSubProds_eq, mapIf_eq, ih,
        List.filter_cons, hj, List.flatMap_cons, List.filter_append]
      rfl
    · have hj' : ¬ (Nat.mod (Nat.mul (Nat.pow 5 j) S) 625 != 0) = true := hj
      simp only [fastCandsFor, hj', ih, List.filter_cons, hj, Bool.false_eq_true, if_false]

/-- Compute the same candidates as `candsA`, applying the ledger and window checks during generation. -/
def fastCandsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  fastCandsFor O S N (List.range 4)

theorem fastCandsA_eq (O : List ℕ) (S N : ℕ) :
    fastCandsA O S N = candsA O S N := by
  exact fastCandsFor_eq O S N (List.range 4)


/-- Filter out dead candidates before selecting the least surviving candidate. -/
def firstFast (X Y l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun v => !dead X Y v)
  match minOpt live with
  | none => none
  | some y => some (y, live.filter (fun v => v != y))

theorem firstFast_some (X Y l : List ℕ) (y : ℕ) (r : List ℕ)
    (h : firstFast X Y l = some (y, r)) :
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  let live := l.filter (fun v => !dead X Y v)
  have hlive (v : ℕ) : v ∈ live ↔ v ∈ l ∧ dead X Y v = false := by
    simp [live, List.mem_filter]
  change (match minOpt live with
    | none => none
    | some z => some (z, live.filter (fun v => v != z))) = some (y, r) at h
  cases hm : minOpt live with
  | none => simp [hm] at h
  | some z =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hy, hmin⟩ := minOpt_some live _ hm
    obtain ⟨hyl, hyd⟩ := (hlive _).mp hy
    refine ⟨hyl, hyd, fun v hv hd => hmin v ((hlive v).mpr ⟨hv, hd⟩), ?_, ?_⟩
    · intro v hv hd hne
      exact List.mem_filter.mpr ⟨(hlive v).mpr ⟨hv, hd⟩, bne_iff_ne.mpr hne⟩
    · intro v hv
      exact ((hlive v).mp (List.mem_filter.mp hv).1).1

theorem firstFast_none (X Y l : List ℕ) (h : firstFast X Y l = none) :
    ∀ v ∈ l, dead X Y v = true := by
  let live := l.filter (fun v => !dead X Y v)
  have hnil : live = [] := by
    change (match minOpt live with
      | none => none
      | some z => some (z, live.filter (fun v => v != z))) = none at h
    cases hm : minOpt live with
    | none => exact minOpt_none live hm
    | some z => simp [hm] at h
  intro v hv
  by_contra hd
  have hv' : v ∈ live := List.mem_filter.mpr ⟨hv, by simpa using hd⟩
  exact List.not_mem_nil (hnil ▸ hv')

-- Adapted from @aroth01's proof for the repeated prime 5 with exponent 2,
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.lean.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti
    one_add_le_B B_nonneg two_pow_of_no_odd_prime)

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 625 * Pi) (626 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (5 ^ 1 * S) % 5 ^ 4 == 0 then 0
  else if (5 ^ 2 * S) % 5 ^ 4 == 0 then 1
  else if (5 ^ 3 * S) % 5 ^ 4 == 0 then 2
  else 3

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 128 + 1) * 626 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc313 q hqP (e ▸ (hg q).1)) (fun e => C.hc13 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/-- Replay a preorder stream packed into unboxed 57-bit base-six limbs (sentinel `1` at top of each limb). -/
def hsearch (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | f + 1, limb, more, X, Y, N, O, S, Pi, l =>
    bif limb == 1 then
      match more with
      | [] => none
      | limb' :: more' => hsearch holes f limb' more' X Y N O S Pi l
    else
      let rest := Nat.div limb 6
      match Nat.mod limb 6 with
      | 1 => bif upOkA Pi S then some (rest, more) else none
      | 2 => bif lowOkA O S Pi N then some (rest, more) else none
      | 3 =>
        match firstFast X Y l with
        | none => hsearch holes f rest more X Y (2 * N - 1) O S Pi (fastCandsA O S (2 * N - 1))
        | some _ => none
      | 4 =>
        match firstFast X Y l with
        | none => none
        | some (y, r) =>
          let O' := opensCons y X O
          let S' := (y + 1) * S
          match hsearch holes f rest more (y :: X) Y y O' S' (y * Pi) (fastCandsA O' S' y) with
          | none => none
          | some (afterLimb, afterMore) => hsearch holes f afterLimb afterMore X (y :: Y) N O S Pi r
      | 5 =>
        bif holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) then some (rest, more) else none
      | _ => none

theorem hinted_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f limb : ℕ) (more : List ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ)
      (l : List ℕ) (out : ℕ × List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      hsearch holes f limb more X Y N O S Pi l = some out → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [hsearch] at h
  | f + 1, limb, more, X, Y, N, O, S, Pi, l, out, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold hsearch at h
    simp only [fastCandsA_eq] at h
    cases h1 : (limb == 1)
    · simp only [h1, cond_false] at h
      split at h
      · cases hup : upOkA X.prod (succProd X)
        · simp [hup] at h
        · exact up_kill C hs hup
      · cases hlow : lowOkA (opens X) (succProd X) X.prod N
        · simp [hlow] at h
        · exact low_kill C hs hlow
      · split at h
        · rename_i hnone
          have hall := firstFast_none X Y _ hnone
          refine hinted_sound C holes hh f _ _ X Y (2 * N - 1) _ _ _ _ out rfl rfl rfl (by omega)
            (fun _v hv _ => hv) (fun _v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · contradiction
      · split at h
        · contradiction
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstFast_some X Y _ y r hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
          split at h
          · contradiction
          · rename_i afterLimb afterMore hleft
            by_cases hy : y ∈ P
            · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
                unfold cands
                rw [opens_cons]
                rfl
              exact hinted_sound C holes hh f _ _ (y :: X) Y y _ _ _ _ (afterLimb, afterMore)
                (opens_cons y X).symm rfl rfl hy1 (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv)
                hleft (incl hs' hy hyX)
            · exact hinted_sound C holes hh f afterLimb afterMore X (y :: Y) N _ _ _ _ out rfl rfl rfl hN1
                (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
                (fun v hv => hII v (hsub v hv)) h (excl hs hy)
      · cases hhits : holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N)
        · simp [hhits] at h
        · rw [List.any_eq_true] at hhits
          obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := hhits
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
          exact hh _ _ _ hmem hs
      · contradiction
    · simp only [h1, cond_true] at h
      split at h
      · contradiction
      · exact hinted_sound C holes hh f _ _ X Y N _ _ _ _ out rfl rfl rfl hN1 hI hII h hs

theorem hinted_chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False)
    (f limb : ℕ) (more : List ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : hsearch holes f limb more X Y N (opens X) (succProd X) X.prod (cands X N) = some (1, [])) :
    St P X Y N → False :=
  hinted_sound C holes hh f limb more X Y N _ _ _ _ (1, []) rfl rfl rfl hN (fun _v hv _ => hv) (fun _v hv => hv) h

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)

theorem from_initial
    (initial : ∀ {m P}, Ctx P m → St P [3, 7, 13, 23, 79, 157, 313] [2, 5, 11, 17] 19 → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hS he
  dsimp only
  intro hm hm4 h23 _hodd _h3 _h9 seed13 h7 _hsmall
  exfalso
  obtain ⟨hP, no5, E⟩ := setup hn hS
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  let m := padicValNat 2 n
  change (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  have notCore {c : ℕ} (hc : c ≠ 5) : c ∉ ({5} : Finset ℕ) :=
    fun h => hc (Finset.mem_singleton.mp h)
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP (hK5 4) E
  have seed313 : 313 ∣ 1 + 5 ^ 4 := by decide
  have p313 := S7 313 (by norm_num) (by decide) (by decide) seed313
  have p157 := S1 157 (by norm_num) (by decide) (by decide) 313 p313 (by decide)
  have p79 := S1 79 (by norm_num) (by decide) (by decide) 157 p157 (by decide)
  have p23 : 23 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩⟩, by decide⟩
  have p3 := S1 3 (by norm_num) (by decide) (by decide) 23 p23 (by decide)
  have p7 : 7 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h7, hn.2.ne'⟩⟩, by decide⟩
  have p13 := S2 13 (by norm_num) (by decide) (by decide) seed13
  have no11 : 11 ∉ P := fun hp =>
    (by decide : 11 ≠ 23) (S3 3 (by norm_num) (by decide) (by decide) 11 hp 23 p23 (by decide) (by decide))
  have no17 : 17 ∉ P := fun hp =>
    (by decide : 17 ≠ 23) (S3 3 (by norm_num) (by decide) (by decide) 17 hp 23 p23 (by decide) (by decide))
  have seed5 : 5 ∣ 2 ^ m + 1 := by
    have hdiv : 1 + 2 ^ (2 * 1) ∣ 1 + 2 ^ m :=
      one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four (one_dvd m) (by decide) hm4)
    rw [Nat.add_comm]
    exact (by decide : 5 ∣ 1 + 2 ^ (2 * 1)).trans hdiv
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    have hl : 5 ^ 4 * 5 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      rw [mul_comm (5 ^ 4) 5]
      exact mul_dvd_mul (seed5.trans (dvd_mul_right _ _)) hd
    rw [E, show 2 ^ (m + 1) * 5 ^ 4 * (∏ p ∈ P, p) =
      5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) by ring] at hl
    have hv : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by decide) hl
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hv with ht | hp
    · exact (by decide : ¬ 5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) ht)
    · obtain ⟨p, hmem, hdvd⟩ :=
        (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by decide : Nat.Prime 5)) _).mp hp
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide) (hP p hmem).1).mp hdvd
      subst p
      exact no5 hmem
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hc5 => S1 c hc hc2 (notCore hc5)
      s3 := fun c hc hc2 hc5 => S3 c hc hc2 (notCore hc5)
      s6 := fun c hc hc2 hc5 => S6 c hc hc2 (notCore hc5)
      hc313 := S8 313 (by norm_num) (by decide) (by decide) seed313
      hc13 := S4 13 (by norm_num) (by decide) (by decide) seed13
      led := hled
      hm := hm }
  refine initial C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp19 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact fun hp => (hP 2 hp).2 rfl
    · exact no5
    · exact no11
    · exact no17
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    have hne5 : p ≠ 5 := by rintro rfl; exact no5 hp
    have hne11 : p ≠ 11 := by rintro rfl; exact no11 hp
    have hne17 : p ≠ 17 := by rintro rfl; exact no17 hp
    have table : ∀ i : Fin 19, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 → i.val ≠ 11 → i.val ≠ 17 →
        i.val ∈ ([3, 7, 13, 23, 79, 157, 313] : List ℕ) := by decide
    exact table ⟨p, hp19⟩ hpp hp2 hne5 hne11 hne17

namespace CompressedFrontier

private structure WorkUnit where
  x : List ℕ
  y : List ℕ
  n : ℕ
  fuel : ℕ
  limb0 : ℕ
  more : List ℕ

private def unit (x y : List ℕ) (n fuel limb0 : ℕ) (more : List ℕ) : WorkUnit :=
  ⟨x ++ [3, 7, 13, 23, 79, 157, 313], y ++ [2, 5, 11, 17], n, fuel, limb0, more⟩

private structure ValidatedUnit where
  data : WorkUnit
  refute : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m → St P data.x data.y data.n → False

private def delta (prev : ValidatedUnit) (dropX dropY : ℕ) (x y : List ℕ)
    (n fuel limb0 : ℕ) (more : List ℕ) : WorkUnit :=
  ⟨x ++ prev.data.x.drop dropX, y ++ prev.data.y.drop dropY, n, fuel, limb0, more⟩

private def stateOf (u : ValidatedUnit) : List ℕ × List ℕ × ℕ :=
  (u.data.x, u.data.y, u.data.n)

private theorem valid_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (deps : List ValidatedUnit) :
    ∀ X Y N, (X, Y, N) ∈ deps.map stateOf → St P X Y N → False := by
  intro X Y N hmem hstate
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
  change (u.data.x, u.data.y, u.data.n) = (X, Y, N) at hu
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl, rfl⟩ := hu
  exact u.refute C hstate

private def cert (u : WorkUnit) (deps : List ValidatedUnit)
    (result : PLift ((Nat.ble 1 u.n &&
      (hsearch (deps.map stateOf) u.fuel u.limb0 u.more u.x u.y u.n
        (opens u.x) (succProd u.x) u.x.prod (cands u.x u.n) == some (1, []))) = true)) : ValidatedUnit :=
  ⟨u, fun C => by
    have ready := result.down
    rw [Bool.and_eq_true] at ready
    obtain ⟨hn, checked⟩ := ready
    exact hinted_chunk_sound C _ (valid_mem C deps) _ _ _ _ _ _
      (Nat.ble_eq.mp hn) (beq_iff_eq.mp checked)⟩

set_option maxHeartbeats 0 in
noncomputable def e0 := cert (unit [8191,739,733,367,61,37,31,19] [31231,16381,1951,487,229,127,73] 131041 36 209967984812469484 [189165107635101015,188068243704437397,235577994048238486,210492708703592782,231921835918360406,213624195835950454,207057444026463196,236779810813102732,206839748268060940,207037240900148614,236915198690946284,228777236254508924,189287429338303868,228771218235452811,206851050244001511,188034845335279910,2399499]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e1 := cert (delta e0 2 3 [524287,262111,131071,15607,8191,1951,1279] [1048573,867871,524221,499423,378583,216967,40927,16381,2557,739] 2097145 41 214961779676229796 [209988578977180725,188654954818917980,207444108351957898,236799534706472468,228790804880959335,207531548964676246,188553880288310534,209999459318035846,207059794951417652,188068252725832556,235561938545199915,236083844237146251,192819302697839595,228777340738436763,188166419490121899,1852]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e2 := cert (delta e0 2 3 [262111,131071,15607,8191,1951,1279] [216967,40927,16381,2557,739] 262111 55 228776778835965424 [189388442319895378,228794096105634111,206840390520748412,236779810811793958,188147091114211803,206840390844919341,207530623831685596,231907730790630980,206834735611712871,206857212331844044,214958993996553002,209446991235527492,210716033190091012,206921730286163144,210679346386108642,210490423495602824,209982610542680943,232649690983610278,188742328564505924,211323195408053511,192209646421638560,228777327678848667,31355444988630051]) [e1] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e3 := cert (delta e0 2 3 [83820511,63926143,4194271,2619391,1048447,867871,524287,499423,131071,15607,8191,1951,1279] [33554167,16777183,6942967,2096893,1048573,378583,262111,216967,40927,16381,2557,739] 1341128161 40 236207582314094224 [207056975899280565,206923979335843820,207040597739754507,211102058285796512,232526595521302976,210679357209282415,206853999703687792,228776296678758021,188065340248223146,231907819615732287,188065329305804883,207550813850635023,206958772541019656,188756501362173015,309]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e4 := cert (delta e0 2 3 [1048447,867871,524287,499423,131071,15607,8191,1951,1279] [1048573,378583,262111,216967,40927,16381,2557,739] 2096893 58 211198991548796776 [232429648824534076,203993305364221251,188675159280635007,170379332065105185,210493242378060867,228790881122050136,236086261906656657,214876700440763457,231905936759243235,254471774390008683,231922238693621961,210679346325379815,188756512126892840,228858656931835797,188068646417832022,191805653032981510,231922238695923867,188756512188705345,209988109093228257,189385149560385122,207530924953422405,189351311055772484,207530925022286661,207530624142912266,188135964076894148,233123628498975747,188064859614064874,66663]) [e3] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e5 := cert (delta e0 2 3 [1048573,867871,524287,499423,131071,15607,8191,1951,1279] [1048447,378583,262111,216967,40927,16381,2557,739] 2097145 48 169229261827048852 [213641446423329813,210712327115652741,170884704784899004,206941310442996867,188065263701450181,192313450760412771,236797652090689899,213638792975809365,211323131885023040,231919585176130760,231905847454379331,188559587324545942,188169643304805771,191809046327254683,214146584001322395,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e6 := cert (delta e0 2 3 [2096893,1048573,1048447,524287,499423,131071,15607,8191,1951,1279] [3471487,2619391,867871,378583,262111,216967,40927,16381,2557,739] 4193785 42 203911372999542952 [210612199179158554,192331252367156936,232650644462982339,236083530290126420,214842923611905621,188775778576751632,228859153650825063,191691014978017820,209988659817377727,207056571450592526,228776766510983276,189162845613901461,214842858308684619,112019350124]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e7 := cert (delta e0 2 3 [1048447,524287,499423,131071,15607,8191,1951,1279] [867871,378583,262111,216967,40927,16381,2557,739] 1048447 41 210493727782241284 [189250130636789030,228777341107999587,228777314676956331,188068712135842172,236692750402265638,228875036974989963,192905909531048686,192905972981798811,207042868534171515,236813638089644840,231925059420636548,188169739152311655,188065262186713899,236303424536528290,236083844227073932,236083910914913060,228771070234167051,207650046775483179,214756331277686420,231941984227643692,24181425879964]) [e6] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e8 := cert (delta e0 2 3 [524287,131071,15607,8191,1951,1279] [499423,378583,262111,216967,40927,16381,2557,739] 524287 35 211187145814835788 [206921235874686176,236779810819919878,231905949811804821,214978249812826203,192818849846506400,193021956284611947,207037230791599851,206857212340480586,228858685721751620,214842923620583637,213638797277305796,206853451577576624,231905925817930684,228858981404472556,214964545154306854,231908601211352300,191690858351967140,51]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e9 := cert (delta e0 2 3 [131071,15607,8191,1951,1279] [262111,216967,40927,16381,2557,739] 262141 51 236207661250214332 [232615852898837955,188556761872551004,188166915816640834,189264301086456124,231919574283691647,189264237889233807,211220540123496747,189284518970801331,253371750860219019,233124029278971538,192905886392036516,257498118470270427,188640914141206503,189250743723263128,188556776787821451,214146592710636802,206839750145927708,188068553131632652,188169643253289771,228777341463457179,228788000752030755,207646590407644072,231907730058691370,236083390661705717,192819302579159876,4032404338156]) [e4,e5,e7,e8] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e10 := cert (delta e0 2 3 [15607,8191,1951,1279] [216967,131071,40927,16381,2557,739] 249697 34 213641054299946476 [209985851466999562,236912858287472144,214148867135488551,228777236321500072,233256634915047788,188132670656783259,189287429379133059,231907730802148491,192210038605254986,236695175648432907,188064859533443380,206839748378595916,188169240548195020,235562005601576331,206834746014974476,3109750150]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e11 := cert (delta e0 2 3 [15607,8191,1951,1279] [40927,16381,2557,739] 124849 56 231409321173856180 [206839346038385679,210678902258461443,236155937004269984,211099720421321227,188674229855044784,188654878211694177,189250130594845071,232526480810576709,206853932174724994,189264301378718638,210493255428685131,206958234994711436,231417902908326795,214233944877113743,188065264072883811,233160703816606479,232429648761035265,206839750135569675,236083530290423451,188147078485359243,188034229749297447,151131447783]) [e2,e9,e10] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e12 := cert (delta e0 2 3 [131071,16381,8191,1951,1279] [40927,15607,2557,739] 131071 39 214149244454829784 [188779163712116134,188147089723669005,235575719330852758,228771544329539979,206851050234126424,228788612842444588,236309062473561908,188068554996247426,236779874252516583,206834123866747803,188067691225167718,189162847720450792,233037112291752477,236083844119610716,209970866808363591,231907806306503259,207460862995538756,145492712407892]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e13 := cert (delta e0 2 3 [1951,1279] [2557,739] 7801 37 215080147615714804 [206839905037821166,188068620598784223,206839919921223591,236813640185481819,188034766987548232,228771683594658742,206851049802264262,207444108291725188,228777325863228746,236881434317817003,206922030760976523,207022745684637172,233123706792404192,214148841091362891,308]) [e11,e12] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e14 := cert (delta e0 2 3 [524287,8191,5113,2557,1279] [499711,378361,357703,262111,216967,131071,72223,40903,31231,16381,4513,1951,739] 524287 56 210589628376932596 [235578005361811827,207042950588123251,206939053482743432,209988263694874881,188742395814035600,210493179137765901,233124107691796082,209988107036762895,235561089469089224,188034699810004868,211207373198768116,228771623064936838,210002212576232619,189283981726830446,188068179126514773,214146579649988326,206853477638721795,213638719400463766,235561614071942211,236779787592222502,207022745996540230,213626938581679556,188034699802665916,214146440332241067,207665931118615654,145175332363076]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e15 := cert (delta e0 2 3 [8191,5113,2557,1279] [216967,131071,72223,40903,31231,16381,4513,1951,739] 262081 61 213136521545947888 [206839346038397182,210002761073585361,214233879928892384,206958237050653580,189250132822009431,203707924551877989,188065344947834974,189283983482082081,206955414179054055,203707915732533219,206840377391392174,206853947823480646,188556776797348101,207649407216288231,209472406981847228,209987715167514388,206837464815047036,233242125937174533,192920392458004996,214756320014507931,214961659961729158,231905780102844524,236185001418582921,188556701031783051,188065261947601965,228794189851356039,233124096497100284,31357848159348646]) [e14] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e16 := cert (delta e0 3 3 [] [] 733 44 211209724006108120 [210562847290744688,225797543087724124,236170514522366335,206856675051477500,188166994109133578,207545117159759740,209967982998148496,236286560701501323,236779810811740648,188169239953608076,207022746409757980,236205151482794354,232427685666157480,228777343359743212,188132669931190443,188553798950706460,236779787540351691,188147091114210692,24194417384871]) [e0,e13,e15] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e17 := cert (delta e0 3 4 [] [] 367 48 203859870783525712 [231922316382338974,207462812710547794,206839920586359296,206839346038100619,192209633057215755,207056571430671951,188558553850102502,228777342915203560,189162847409178795,214975829705859519,207059391836579180,188034699813303014,188164001167230988,25188491500]) [e16] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e18 := cert (unit [429823,131071,7933,3967,127,73,37,31,19] [235519,149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61] 429823 58 203988133054760680 [188657305323432688,209982557995559811,206851050232484422,228777247458722972,231919511115098571,188064859606220181,236085820676323509,228777236321423595,232427781515046364,188065901849434436,188068620602047341,236170449209036007,236085819952648732,210695439710473724,209984885349070515,232427753220227458,233256636668653323,209968922621254659,206834669522151860,188068083054423868,191721017925403942,236272063944663483,206921251031478759,3110209011]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e19 := cert (delta e18 1 0 [1048573,1015423,524287] [942079,741679,429823] 1048573 52 210563670353742814 [236085805388699488,189250273963506511,211103061115452717,236272074578349572,214857345154289679,228788531958803564,206958302063455311,203708249213516013,209985901894392003,209480844796608261,206839371375107991,209982626140940128,233037060281096092,214758216715541637,214372285854612896,236083910984845220,228777327677687451,192939737401794651,192943431401691003,231907821792545535,191803378053578276,31355912704480827]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e20 := cert (delta e18 1 0 [1310719,1015423,524287] [1074559,1048573,942079,741679,429823] 2621437 30 235575719621490124 [207022746409726875,207060332498801583,214944420128077862,236083843875786860,189249753267664372,191690858351920731,229569106191029403,188166418847425316,235561167829892572,188034767031215404,206856675291424204,206856675291424196,207054153085738628,188164005507598916,518561727]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e21 := cert (delta e18 1 0 [1048573,524287] [1015423,942079,741679,429823] 1048573 41 189264311970929446 [207531473087797941,225847996869692576,188558958236145975,188166421373242773,232649682276388983,209971184721078364,236306883754714024,214146583689458151,233039017219615076,207022745692841896,206840218554959451,231907806304310252,189249751888179712,233123715818862567,207530611518365162,207463750970591366,228790425691186832,207022746046928710,206839894102175972,231908131258217007,14404731]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e22 := cert (delta e18 1 0 [524287] [429823] 524287 63 231921849414332260 [206839750145591829,189351287534366308,188065354830602565,188559509394849069,228858983158270311,206839348152976965,207059966749501186,233123629160744300,210409068011266780,235563889293167590,214368901008693500,214149244031561110,211218126071831302,207652776471916588,236820299276725226,214248061311122566,188758863112556432,214857346968313797,211308923725503718,206839750849312299,236272074586436584,207530621656760859,231905011566240242,214148870066698395,192905972968465316,207568163168649772,188558555529734048,207646598765702728,193021965002088746,206834123885456859,211302757555029963,236817423796017296,188166420943492988,207444108403792743,236780191750009346,188064859594145163]) [e19,e20,e21] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e23 := cert (delta e18 2 2 [] [] 126913 57 236002189839635728 [236185001067264321,206853477657199755,214965202372325692,207530545467521504,189162845957975456,214335037180726683,231907730863220948,207666803658730732,236083391387237756,236303433205357988,233037045527016075,207466035020282176,209982558367969436,228872684238142629,188065893224558145,189249753579567435,192937322987380923,228788520754644735,189365808419069607,206921251474344231,236083534338000808,233225591882613387,229467561722564955,209988644581683308,236915198642476934,189162845232899739,207060421753838139,228777314617079846,213624992598750022,188062445433677030,214756398395135518,31355910830399786]) [e18,e22] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e24 := cert (delta e18 3 14 [16777183,1048447,524287,74167,8191] [241172479,60293119,14598559,5077759,2096893,2031103,1310719,1048573,942079,912409,262111,235519,163819,131071,126943,94207,81919,40639,29209,26863,20479,18541,16381,10159,9343,7933] 268434913 46 206839828923226858 [206955951481229601,203704689872065803,213627434517057250,231919506831790275,206922110870028592,188556309091707682,231907817448749038,214148856923516326,233160704057398054,206935748411595610,210699563985493264,209988722995946696,188068084818020660,209971341026383347,188135794339661396,14404732]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e25 := cert (delta e18 3 14 [74167,8191] [262111,235519,163819,131071,126943,94207,81919,40639,29209,26863,20479,18541,16381,10159,9343,7933] 296665 45 203860592446784176 [231938773904893774,203860592447564031,189283592022612543,210614469976359627,214863457198001528,209985431709362025,188135789946158901,231919574654684182,233239709698663923,209497706153933601,211187146169130831,210577802029774755,214148869673428286,228776777314368140,188147235094432546,214758604194834663,112018003395]) [e24] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e26 := cert (delta e18 3 14 [655351,524287,81919,8191] [1048573,1048447,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1310701 39 206955470312716456 [210611180455368711,231919509421758152,188558957935245909,209982623672286963,233124107681991117,214368900656254977,228776844794580195,209987704646633397,233239762364199243,209982610903231563,231905784325413268,236901495545488750,207022745995179430,207635301614729942,192398086113550076,188034856538272000,86428390]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e27 := cert (delta e18 3 14 [2991103,1048573,1048447,524287,81919,8191] [11960173,2096893,2031103,655351,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 23928817 46 209497862288002960 [231908131019649082,188661053682653241,235564367763136557,236085807201330442,206941948240493397,232430663193670827,206921734589247500,214335060396199942,228777247499538952,192905961854436987,209982477768786879,188132672470754728,188135856761188780,209982610250141134,233143385277788163,191792106614165955,11139]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e28 := cert (delta e18 3 14 [1048447,524287,81919,8191] [655351,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048447 48 188762631093943120 [228787988188168923,236779808949046492,207444082221886844,210696611937957242,207547455026734006,214961323205123408,214981081506173109,214944799613207456,188032052832318884,213625054941649191,210004641865544284,188064859615977836,207530546141545192,213625159736164292,207444081556820900,236083530339131060,188136326987883880,188062441210842496,188132669932854556,191822980233712198,66687]) [e27] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e29 := cert (delta e18 3 14 [81919,8191] [524287,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 655345 40 206941388889984652 [206935746950376129,214944864614611264,209988644581620915,188064859614299270,188065893090701043,235575730514870091,235563889222057419,207057511077051620,207466196222780774,228793782346280450,214148841759611300,206839750145871620,188153356208041864,209999459318036205,671813807924]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e30 := cert (delta e18 3 14 [81919,8191] [149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 163837 69 236156877373479400 [210595172811557173,210597939068269887,210715563326138552,188677444549912755,206839920224916561,229482069977999686,206935733900047916,214148867870926858,206839920224923220,206856274080492268,188164627586737076,170802890662984395,236286573963890247,188654941346959063,211206060168462999,231919508988695655,210490813030475218,207545030158676240,236695166942695508,231919589612054869,207646600618325211,207444092694857450,228788000804000396,188553877315149190,69]) [e26,e28,e29] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e31 := cert (delta e18 3 14 [524287,262111,94207,8191] [16121887,10403839,10076179,5077759,2031103,1310719,1048573,741679,524221,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 16777153 65 211322428151997520 [213625066137603976,236901965738871051,232427228662712828,193025388761482924,207466101886916140,191690063485729802,193007445621680283,191791626262179136,191823517636736812,225912871582556415,188147170215954277,188062445481880450,209971261158723381,231433783906275208,209968907766731659,203886671343037654,210693465417658978,211187081216754920,214349558120662347,210002750189664861,210614450034471968,236207504572829048,233123652682180035,236083391335727848,188068082946649324,214349555895684328,233157480294230372,211100162004093765,206922122065219846,671706272110]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e32 := cert (delta e18 3 14 [262111,94207,8191] [163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524221 62 232949647275696208 [189269473475963149,214352420490850227,203976326107003989,188677519286121453,206839828497727569,211306102665984814,231905858337918856,207649004519634501,207545041096295276,206955024482916926,225641663704073391,214369384150477666,214335441635434256,189269876168708420,206851037465500071,213137473112557299,211302824371321917,236083844227066444,211100094888315644,518375932]) [e31] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e33 := cert (delta e18 3 14 [1048447,524287,94207,8191] [741679,262111,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048447 37 211187158575149404 [209985758287222635,188556672664803291,188556778972737058,236085815980123407,207023277133336450,207444092691555267,207057119314452932,206853475057431940,228777252163831749,214335037177096156,231939163470268966,207444110179613570,206851661478098954,214758604130979662,189249751816196355,51]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e34 := cert (delta e18 3 14 [94207,8191] [262111,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 376825 40 188640851021540524 [232602740023866394,188654954405740174,211288641122749953,206955481304596666,232647276930002588,206941310391207334,188654954407475709,228872697590707761,206851586083783617,233834951503138053,209988579276161488,228872712102908636,236918021566369666,206921730286156629,236779810811521798,211325313122828187,207037230668995664,870984231741746]) [e33] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e35 := cert (delta e18 3 14 [131071,126943,8191] [1310719,1074559,1048447,942079,741679,524287,429823,262111,235519,163819,149503,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2097121 33 211187146179582676 [236083530338850656,210004641873980806,211102058295874028,214857346657863296,229467548773929766,209999458969011740,188068620601814066,236895857254901974,189168786095157735,188062614857677191,213655553858508142,229402985307956372,229468502092533212,228777325822872956,191803245986725035,1852]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e36 := cert (delta e18 3 14 [131071,126943,8191] [94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 131071 64 231382598993877394 [214220297963949109,191690926143124851,232551890640634479,192311100078771045,214233566459911287,211187170110426716,233123652683860736,231908757811990408,228777247457277860,210492698192327715,210493168738896268,206854010597442831,192429534088183803,7051566156318915]) [e35] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e37 := cert (delta e18 3 14 [149503,126943,8191] [524287,262111,235519,163819,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 598009 43 232344636393189592 [207564373028100142,231908209262889680,232427781143384824,192215197215233450,211203236278798396,210493168720414251,188776183698771286,206853479098364721,206941937779566310,231919510812486861,213625054961478165,231905936702081908,188067680713889260,188068647134754604,228777247447563051,213638718610781156,401020]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e38 := cert (delta e18 3 14 [524221,262111,126943,8191] [429823,235519,163819,149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524221 46 203708372960396368 [232630339437314488,232427700542710786,232499785052057926,214842914660906517,213641043787181505,211102068745934128,206958235297047436,214978807121163435,207466504855301540,236794306678812452,236083844237146251,209982624034980476,214355187298498918,231919431005804380,11139]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e39 := cert (delta e18 3 14 [262111,126943,8191] [235519,163819,149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 262111 46 210493244979980020 [188558958355065704,188742330853448277,210695439393268653,189250130596564851,210614930670121653,210710389477284051,188756516166323740,188640914091143061,188778610879893604,189163211726550765,189264300705751371,214148867488592811,236170830506511874,207040216910583435,209985850027803219,233155065880047147,236779863134578444,231905780103084068,207463777696922133,188553877988396564,213638627612255247,189249751764223941,51]) [e38] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e40 := cert (delta e18 3 14 [126943,8191] [235519,163819,149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 253885 40 207037293918910162 [188034793091899040,209971337035151901,188553877321836986,192418772079111219,214335441324982851,189388362482451812,231936355068523035,188756501365875620,207037293925284951,233124029390002412,207037304389618971,188553475416359438,235562005894435623,189249753941003715,188068083054386271,206839893811879462,207561956859845452,231904909754387732,228794162912330667,213655562868207916,308]) [e39] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e41 := cert (delta e18 3 14 [16121887,524287,149503,131071,8191] [14598559,12058531,11960239,10403839,10076179,5077759,4194271,2991103,2990059,2621119,2031103,1310719,1048573,1048447,942079,912409,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 16121887 39 236289371653316116 [191788830858996700,231922293404280315,191690936604149319,213624219055008651,188034778173798352,236083391468098690,228771696704581244,209968920766725315,206851050175697152,214335504471509553,228858985675977100,228872699836399498,191718756014483722,206957834053666791,191791952779724367,112011005031]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e42 := cert (delta e18 3 14 [524287,149503,131071,8191] [5077759,4194271,2991103,2990059,2621119,2031103,1310719,1048573,1048447,942079,912409,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 8388577 67 192920396460585616 [192313461526797759,209476719492870435,188674623799459983,188556672614693025,236309119380670557,213627014106177764,188553475334291500,189365861456862358,206851570132422759,225944372152180323,203907844535032279,188136405350192073,188640391733305324,236086194681752320,232430112850133937,231919576468908111,236083545636738747,235578932309969660,170955846266223765,189250132825361757,188166822194838975,188556607732519095,188758854384992014,228771683595000597,232429660059531051,210598082391629248,206922109046012300,233834635508905930,210710315474841694,206958772289077262,189286410713586567,228776699022612891,236170505509452243,213625079205303050,207059795245591503,228788521478052711,672107521414]) [e41] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e43 := cert (delta e18 3 14 [4194271,1310719,1048447,149503,131071,8191] [2991103,2096893,2031103,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 8388541 47 231383341760826952 [210712742216246583,231939319884788936,210493649789123451,207037230437206316,236817399557672331,229380433582039370,236286493844937002,229402985670651266,189249751885068170,192905963951725743,188135388813492700,192296550516296811,188064859604277543,188776183698738921,24196181499885]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e44 := cert (delta e18 3 14 [2031103,1048447,149503,131071,8191] [1310719,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2031103 61 210403362380121424 [209971276085430382,232628073830111787,192210010305733138,232630335406506982,236170503376332292,188660516136628988,232430195264363919,188762546278281831,192297022463245197,192939737453536623,189283580466885375,231905936751157527,232633092422184747,229403533857042688,210693464885165348,188640864446397286,231905847584783938,188147219613513819,188065355376015352,210411273413701281,236083922159898117,207042868293378862,233124029390042372,188034391131236516,210001809883761927,214842912494201018,209988733837784996,231936409608780302,191788805152467740,51]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e45 := cert (delta e18 3 14 [2096893,1048447,149503,131071,8191] [2031103,1310719,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2096893 59 209988183415396816 [207037230437473508,213625055019985046,229484408324551617,211325380542893258,235578007115386400,236083530290039662,236693272848137727,169254653925006667,210490421209694686,189162688506353552,231905779984157931,189249803413776778,189269877982684491,210691127431089387,206921721528591970,206853451537809046,232636148908196391,233124031856892795,188068252774875747,188065732371698470,206851049802264262,213627014106171112,192212763987673792,236695167305260539,188559426616661859,24194377074046]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e46 := cert (delta e18 3 14 [1048447,149503,131071,8191] [942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048447 40 236203899213544912 [211827485863365531,214354795104806356,189163300611791684,188065734185366511,232654007902615911,206957843123546512,207037230728014635,229583536694474534,188164013744762084,188558564310527199,228777262374217203,231905873934842276,206854419772063131,213655554513573532,236083519113961412,235563889282538667,14404700]) [e43,e44,e45] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e47 := cert (delta e18 3 14 [149503,131071,8191] [1048447,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1196017 39 214149311572342204 [188742395755489845,188556672664849521,233259039957229155,231919586990342804,228776699022668187,207023125238981991,214368888310573228,228859048508737420,207444107928927987,206857241355653450,188065732022005124,188136355897714629,188167292339751171,207632182397617923,192819463284805796,231907806306486015,211319738032217104,188065901849434256,191803402251476811,111968962576]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e48 := cert (delta e18 3 14 [33554167,4194271,2031103,524287,163819,131071,8191] [38273023,16777183,16248823,2991103,1048573,429823,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 67108333 35 188656909568110035 [188640861545655136,210577801604498884,210715955148319868,209988579691056446,213638714633394566,214355185172098863,211187146237762881,209999469792176912,214842923720996708,214148870106489452,207665932934054972,188062458603032900,191825801343899523,3111415359]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e49 := cert (delta e18 3 14 [524287,163819,131071,8191] [2031103,1048573,429823,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2097145 34 228872631944978128 [213638717100749601,188671868058471861,235575665201883297,207042476413765342,188741952101765006,236794360847593773,235564826758762732,228771672479199740,189162848206979594,188068620307874991,228996745833720838,231907730741683180,236898273544835344,192905886371894084,66687]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e50 := cert (delta e18 3 14 [163819,131071,8191] [149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 163819 43 232547740786081107 [171003661465345796,211201262600987001,213625054960084995,211402108121109418,206834735127953866,214958906634079539,233039006739074362,232653441578122389,209999458596081044,207037293906770516,207023125170079322,206839748388676155,231905847450984035,3118413910]) [e48,e49] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e51 := cert (delta e18 3 14 [2096893,1048573,1048447,524287,235519,131071,8191] [2031103,262111,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 4193785 57 225642382042246222 [232534578496231819,188674623792407109,206856674930639361,188678084825931644,188558957925177105,189249751765809027,192209633057215677,236881434318042939,236085881215049301,189382735078839381,207022745995406445,188064870076961692,188065888740216712,228776699032411522,4032336032662]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e52 := cert (delta e18 3 14 [235519,131071,8191] [262111,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 471037 35 228858683473059436 [188556761864114050,233158914382507912,188062445430084520,214233498927863157,214146597495948356,207059794942756196,236083519113874796,236813640187704028,233157490763873060,188147074494589444,207043039827755559,214335125692943811,189287340082069372,188064859553592459,66663]) [e51] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e53 := cert (delta e18 3 14 [524221,429823,262111,131071,8191] [524287,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048441 42 206839831107614122 [214149400808039842,209987715167523632,188762076091620416,214958906926885863,235575656917727302,206941464995048085,228776766380309037,214233879866365827,231919572135833187,189283593537337371,206921721659322507,206839346040339862,233036735631230038,206854415468885830,228889688896993372,400155]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e54 := cert (delta e18 3 14 [4194271,3438583,524287,429823,262111,131071,8191] [2031103,1310719,1048573,524221,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 4194271 46 209988657699415006 [188065342859743532,214371721766201529,214149320621262999,188640859731436576,232429648762621827,207040595613640551,211201251779134496,203907833662327292,188640861545422065,188654878210279161,210493181730758458,209968912462650686,188677980339027532,210493701669342441,14436956]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e55 := cert (delta e18 3 14 [524287,429823,262111,131071,8191] [2031103,1310719,1048573,524221,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2097145 37 206935759295888608 [210001825360917922,232427781081789932,214978249864608284,207531535972613060,231936356943254252,214965015097056284,206957844930767925,228774522530572869,207054156653838915,207037293925285131,189388832676097850,235575719330299431,188062445481840454,231905925817930683,207037240900103067,188170180313500682,214758229052281407,188034700162726640,5225907446540235]) [e54] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e56 := cert (delta e18 3 14 [429823,262111,131071,8191] [235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 429823 50 171082707273050968 [188034782517330687,232630339449296109,206955024534735964,209985838766352735,206840299104528176,209987715167507000,232429648762390022,206939131432088998,210493623323646346,231925059432574082,211102057862356587,231919572136945196,207057618229509957,188147078779292044,231905011256942247,233036592272838598,192209958195310826,207059794840811787,24184985266214]) [e53,e55] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e57 := cert (delta e18 3 14 [912409,524287,524221,262111,131071,8191] [16777183,4194271,1048573,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 29197057 43 203962155153536080 [210589645174811482,210002214642478251,209971273555696706,210597939075331564,214843304617359891,211319738391934858,209988644581620915,235578005736132878,207043340233796661,207037293926684811,188065810376051570,210710389478716317,211302824672525062,5226310202822048]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e58 := cert (delta e18 3 14 [942079,524287,524221,262111,131071,8191] [4194271,2031103,1048573,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 15073249 50 206840312116032232 [235065568971628100,188759331530522983,206854406772151983,188152794647233515,188640925035458565,209970778035998584,188065261946435500,191690063465846824,206853453400223104,231936356943014458,232545780161049188,206839844399210811,209971275731080581,145491209113083]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e59 := cert (delta e18 3 14 [10403839,1048573,524287,524221,262111,131071,8191] [10076179,5077759,4194271,2991103,2031103,1310719,1074559,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 10403839 47 203708863118475742 [228875439984097017,192923296277289609,188660126421854764,206941310392894761,206941310392850727,235575665252040003,231942062580370581,211207470722296940,214264977437611136,188671878881917364,213627405884784753,211102056167567211,206839346038723568,192333211160491467,236780190296955772,209988722995940181,31426427394830726]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e60 := cert (delta e18 3 14 [1048573,524287,524221,262111,131071,8191] [5077759,4194271,2991103,2031103,1310719,1074559,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 8388577 67 210715955156762200 [209988644631743720,214347353542601102,213625146718915437,192922821266816180,214354782761353467,214146973343020845,189286959153558658,189284453354936931,236272391965360707,188756512188705345,206940918269746173,207037230429425061,210710389416871016,210001809520784936,207043483958539148,188773375647887120,189281175120741477,213638627622846363,189286410666321382,235564289459672091,231919510811125846,214978249815844774,188064870133735748,236881370779606936,189365798208696646,214149716101034727,207444092803708700,188067680591619908,214944418265383894,235561938542907500,213638796974974888,188064859593919664,228777338924396020,188068555002974955,206851049801203846,112009333132]) [e59] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e61 := cert (delta e18 3 14 [10485751,4194271,1310719,524287,524221,262111,131071,8191] [16777183,16121887,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 20971501 52 169254627785862256 [207043418845105011,209971326101402180,188558564370945428,188776263927542248,235578540789840621,214149246325644225,232545702218134413,228790402179586396,232530829646562267,191806146852061846,228858670054574547,210493557650988849,189368212008591956,231908135309350725,231905938574954793,231908668681535691,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e62 := cert (delta e18 3 14 [16121887,4194271,1310719,524287,524221,262111,131071,8191] [16777183,10485751,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 32243773 45 214961819955187492 [210679281139473345,188654954699671688,236086197209520003,211288706174548288,228858684925668896,236692890079125717,211302822566013322,188742502758787472,188558581348542765,189162819915770007,189167913459103126,228794176357088019,210493177074822908,206851037485927839,210608766391974796,210679357268387576,11144]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e63 := cert (delta e18 3 14 [4194271,1310719,524287,524221,262111,131071,8191] [16121887,10485751,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 16777081 38 231907817561306860 [210710326339999137,236814592113400167,236083857167115530,231938762267106880,210678956681331050,189249829765823247,207444094568750571,206941310443231652,232514358358130013,214146971540794316,231921849472852263,228872699052338901,188558568591541725,188773428011540068,214148869322116162,401030]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e64 := cert (delta e18 3 14 [10485751,1310719,524287,524221,262111,131071,8191] [4194271,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 10485751 36 206941310443231660 [228858656981898981,214146579716847927,211325928798109126,231919510812487760,209987715167786901,207060332498807858,235562005601582631,207037230669001030,206957832583686794,189162848134809447,228777314636629167,214944422312978518,207449108364110204,207023125118020292,188067682095155692,231905780101407327,228788599116632812,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e65 := cert (delta e18 3 14 [1310719,524287,524221,262111,131071,8191] [2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2621437 53 232500496977994024 [188132669932854987,188033929228684971,231905013432045003,189369164735255788,210490815324814719,207443483677901391,188132672470799690,206921235815573020,228788612842444653,237374673856279078,231908302923509602,232740360555305708,231919508634313997,188065823485735426,228790425808393186,206840220327179884,189351309184949542,188062445562454311,188164013744715436,207022745684181183,235564905114327044,228788599135287435,235563887105803172,231907730730545546,112010952986]) [e61,e62,e63,e64] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e66 := cert (delta e18 3 14 [2991103,2031103,524287,524221,262111,131071,8191] [1310719,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2991103 40 207043026454612822 [236085815980125776,209999484656716453,189249740640356858,193021956287961003,235563888579002907,206839831045943690,236085817785983847,207460941057005277,211100109348138896,236170504048218862,207056582020689508,188064870136859175,210005649312423219,231919560890469740,188147091114709480]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e67 := cert (delta e18 3 14 [4194271,2031103,524287,524221,262111,131071,8191] [2991103,1310719,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 8388541 31 189351311055772492 [189250132821971781,207060332204868783,207663527279347436,214981070922998084,236083910991804740,193041299172712732,236083391335418091,188558564310812036,231919561543614868,189382787996494702,228959692416268647,236779863728005532,213624992598750022,228788128932197930,228788157480344488,5225983020948543]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e68 := cert (delta e18 3 14 [524287,524221,262111,131071,8191] [2031103,1310719,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 2097145 38 188556607010619892 [211322100151780624,188558553827949968,231905925817930684,207054156653847771,191688041978754182,235563975881904262,193044666345377344,228788000752218459,236794306329162028,206851677155874602,231907817451859220,188135476128290476,192905885668120588,207632106169878508,206834721778116884,188062445542338892,228788623324875124,31355910830316836]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e69 := cert (delta e18 3 14 [524287,524221,262111,131071,8191] [942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048573 41 231436941792586480 [210577342375983733,236083530338564492,188065261947603009,207054156965875803,214843239376028043,231919511114824035,233874383248664662,233036731590091053,229380904148498907,231907808843874020,207561967321056572,192819447818900228,191791547235079936,191820172544257551,42307459491058684]) [e60,e65,e66,e67,e68] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e70 := cert (delta e18 3 14 [524221,262111,131071,8191] [429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524221 37 170194527569823616 [210713071698406935,188064870135694035,189371592442143669,214842912494440551,189264316666581920,188152861784519031,228776790375060651,188553877321836951,231908131310519691,231919430987101995,228771620155802152,236083844230806435,229583549405797796,213627339131702780,207037293925284736,228777236271027812,1851]) [e57,e58,e69] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e71 := cert (delta e18 3 14 [1310719,1048573,524287,262111,131071,8191] [1074559,942079,912409,741679,524221,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1310719 36 188654889095887348 [188640864024807226,228872699836399498,209987715167234625,206935757471500287,188779004507707408,189165107635062285,188166421252646043,192210088065143451,231905011255324827,207057604987694764,236272009165704422,207531562033450635,207037230667835750,191791547235095924,228859048441353435,228794174158982643,3111370364]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e72 := cert (delta e18 3 14 [524287,262111,131071,8191] [942079,912409,741679,524221,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048573 45 236083534759811692 [189365797965380235,189162845978129547,188065261935854979,188556607010572155,188062445501988111,188147078488716141,188149503733296615,209970866808736882,192905961854382592,228858134997261292,191803236935537511,207460876098167296,231908601094076042,231905011255324580,207462810610692171,188135963715258092,228788520754418091,188136432218952171,229583549392557676,191690090250117860,236305840403850459,228858189033919268,206834591875174696,214146592759344628,308]) [e71] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e73 := cert (delta e18 3 14 [524287,262111,131071,8191] [524221,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524287 41 209988163553927356 [188065811946028551,207040584778454757,236780192111182112,210493177074366526,213625066194765807,188779159361857558,206921732108508705,188556607010609446,232649680460484339,213625146364781206,191690936604147980,191822577206869383,188150460781899291,233158522610489601,188068150415664130,206834721837468646,231939164990828032,188152718098503620,14997]) [e72] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e74 := cert (delta e18 3 14 [1048573,1048447,524287,429823,131071,8191] [262111,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048573 36 206955022015648108 [214368888319197063,231908131330099364,231919560937501587,214879510969083814,214146594581534660,207646589734407236,188558555533094972,191690951532200307,228793797214002843,188132670604949924,236083519113978621,188132668078890404,191690953708789323,206851503369366555,189182019079230784,236089553194823308,189385138918585820,214756267788200547,14399300]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e75 := cert (delta e18 3 14 [524287,429823,131071,8191] [262111,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524287 34 231907730137644016 [188132646732317440,206851046245355907,229505015449562524,236083387053828260,191809514697092763,214146592710355995,189365797534100132,236083519114154727,207444097541902844,189365793865755140,189162848084382027,207059794951379997,207632101385257766,231905847162119492,207022746470191942,228777325814713202,24194012846204]) [e74] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e76 := cert (delta e18 3 14 [1048447,524287,131071,8191] [942079,912409,741679,429823,262111,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048447 29 207037230304853836 [235562005599896762,236779810811740648,189388832667434907,207037230667640235,228777236272465082,189351311047653867,236083844240263563,188034700175780348,214944394731694732,236083373693001380,188064859616257916,214146596750152168,188034869598656420,229569030025658668,11108]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e77 := cert (delta e18 3 14 [524287,131071,8191] [429823,262111,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524287 40 207564381695200204 [236692890078575132,213638794790027925,189281164547317916,214148870115167499,188068553239370780,233225210465651943,206840392274825691,231936346037600806,191690925409516196,207037230439399143,214981079641798124,189249751764221350,207037230304845981,257498956289225618,228793625557589835,207646590044864252,206856274080489866,207443953067814596,235563889222057418,229600476065149228,31355898135489020]) [e76] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e78 := cert (delta e18 3 14 [131071,8191] [126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 131071 70 169228643806935280 [231417834012637551,213760480980556351,213624195835935764,214233881803001913,209971273858028804,210407672953342394,192215273093521797,188556699168846987,214349543266331757,225849513048512384,189351690605248267,189351690601857861,188068647143341893,189250128347573254,214979375656389483,188062445481841568,214354797274820974,214146597544293188,236693203487079716,207022745995179430,236083387102775882,189351311047654343,207444092691275115,191690925469360586,207466035031434687,191687271400138922,206839748388673599,236881372946311180,236918019800867739,188031112151348612,193007446216533964,188166420943532799,24181318057996]) [e42,e46,e47,e50,e52,e56,e70,e73,e75,e77] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e79 := cert (delta e18 3 14 [524287,524221,262111,149503,8191] [942079,912409,235519,163819,131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 1048573 40 206853930416501236 [189264301378718643,192296547928294726,189249751886283628,214964142501045579,207567596491598901,233242115353929632,207444092743606484,236170451071785044,206839748382055940,228960608417009302,206958866615793196,207037293562487895,210004641865545572,188558553848103020,206857238393284083,191788805160863300,207463213920415263,228788612118530342,206853479098364900,4032395986918]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e80 := cert (delta e18 3 14 [262111,149503,8191] [235519,163819,131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 524221 45 214964621405189020 [189165120643741155,211322089610746653,235563897648689516,235578396762774884,214250414399634286,188050764527138180,188761686870850689,214944420136213029,206856272696145644,210493259429522714,188034796061738588,236695154001252933,188068084801270869,209971354087117288,206922030764100140,213643864826863912,229569117329112358,86428388]) [e79] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e81 := cert (delta e18 3 14 [149503,8191] [131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 149503 43 214148854808330350 [236800407546039405,211187145796536188,188064870135413024,231908209323266872,207550278008068060,214148843573596616,210493557951638595,228776699018976356,211099780998701997,214758225011508464,188064870133735748,188067680592972940,192818977573496103,231905009403164391,189351309184957322,206851503258791835,188068709857121668,191803245874794891,206851519985630956,206857145234543632,191687266558843082,3111370395]) [e80] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e82 := cert (delta e18 3 14 [8191] [235519,163819,149503,131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933] 262081 43 192818988749676988 [207632166698719131,236901094594835204,206857145516778884,236915198045972234,188034856580222380,189250132813348012,228771696652336923,188034845412184540,188166443132899756,206851050605366668,206857145233110412,235563886401982148,207023594630909564,188136434261878720,193021965002082112,207466035020282175,191788804509545258,213624221905502367,206856274079932796,207460405973137418,236083844119332122,228788466593437420,86428204]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e83 := cert (delta e18 3 14 [8191] [40639,29209,26863,20479,18541,16381,10159,9343,7933] 65521 50 225963246304741744 [255703386934205197,209495116187261776,203905874194259895,210693452295987490,206955023819546355,206955023809431327,232429648460059131,206834669515424110,233140888881090093,188065811958569876,188064859604540421,214149244453144581,214883453896436866,206853453642367756,232427685717962727,207023188014966044,207023125188593931,228787988188402203,206834732961249188,11]) [e25,e30,e32,e34,e36,e37,e40,e78,e81,e82] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e84 := cert (delta e18 3 14 [4194271,655351,524287,131071,126943,81919,9343] [5242807,3438223,2991103,1048573,94207,40639,29209,20479,10159,8191,7933] 8388541 53 210493181791498024 [213638706267266366,192818849917601283,206851648418011420,188033931084461060,203993403339302739,169279493188767814,210593876829921561,206939114079650846,236170906390162641,206834277693244054,231908601494990800,206834732951544740,188034872179975948,231907727942375211,206856674930824876,189249753578209292,112017919371]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e85 := cert (delta e18 3 14 [5242807,655351,524287,131071,126943,81919,9343] [4194271,3438223,2991103,1048573,94207,40639,29209,20479,10159,8191,7933] 10485613 46 232344624049323760 [236780190297187978,211100109692265813,206922098113902344,188034767037944488,188034791234522421,231908762645924421,188062445552371364,191822577285755392,213624219849652347,207022810996225540,192212920352940747,169273862213939079,214067040132056457,192920487753018333,214863455141833803,188065888740215835,214349543315040843,192330377713527140,145111775693883]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e86 := cert (delta e18 3 14 [655351,524287,131071,126943,81919,9343] [1048573,94207,40639,29209,20479,10159,8191,7933] 2621401 51 233157097079945290 [209985849541913319,189369258929808675,214146960353103975,188556761872511235,189250130656710927,236288912241118053,229467496108357108,206834721816810404,207462813382338508,236779787540621258,191690089526208554,255110989355358460,188640859730037147,188756448679617508,206856677569028427,18669667228]) [e84,e85] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e87 := cert (delta e18 3 14 [81919,9343] [40639,29209,20479,10159,8191,7933] 81919 47 191690938823759956 [207568226000159511,236780190296916896,214857346968311235,207531483971701700,231919431069629828,233039017260522051,217876559780872059,206837464815055030,188559504609857416,207039644791747623,209971180741788560,214842914901696808,207562019635999996,188147248223998592,214758225011491798,207054157387460420,188553799755481196,193044612287216295,206851659620972380,188152315391804420,189249725051841771,51]) [e86] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e88 := cert (delta e18 3 14 [9343] [40639,29209,20479,10159,8191,7933] 74737 42 228793787074363282 [188153253645471380,189365861404514541,213627339129789735,188761686025764088,188062445502222645,188135951089924107,214146583697629611,188147246339555840,193027661390587558,188135789934393663,209999458583826358,207463779644748176,188553474618536468,206840377045430158,207057444268405672,228793692747444711,228858186515057948,228788612117371491,189162819133159850,86381595]) [e87] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e89 := cert (delta e18 3 14 [] [10159,9343,8191,7933] 15865 37 188132670677266768 [209968911737342979,206952659843741446,188558553487312107,189162847417886632,214755799762955967,214978258590437475,206922030760976523,189162843369685948,213625133322245727,214958906614533404,213624987902529644,228787988067562918,213625162327338314,191788748616365084,228777169445926719,188164616449264220,66652]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e90 := cert (delta e18 3 14 [] [] 7933 73 170189903418940144 [169228643913031114,192316731001247325,189385152039498507,232340376743678859,170190881115017713,210693384876702843,211186702154283286,228790430101490816,206941469360330139,214248050064641715,214233498568674092,231384109741540436,169254755566008685,231905952358022583,239740080559082876,233242650964181295,214233955692390308,231908292111906051,214335035012063540,236292605998867174,189281164599290108,214843241552811459,228790402176189764,206921251032838510,11]) [e23,e83,e88,e89] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e91 := cert (delta e18 4 16 [260045791,8126431,2620927,253951,131071,16381,8191,5119] [153064063,67108351,66572383,65011447,38273023,33548287,33292033,16252861,12058531,4194271,2991103,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 260045791 41 214855068344005426 [188559519543088906,206955574846081942,214233498567032956,228777343648884700,228793625920663971,207466034769430076,207443936460009986,236912792942282560,236083858672043900,193044520823401708,207668754042872127,207465633878727050,229600476424595108,191791547254915580,672065717919]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e92 := cert (delta e18 4 16 [8126431,2620927,253951,131071,16381,8191,5119] [67108351,66572383,65011447,38273023,33548287,33292033,16252861,12058531,4194271,2991103,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 130022881 49 232344597469815064 [211100172830929857,210577802017412181,214149781696479362,210493166251620656,204007421152371051,229484797908131583,188152324483852172,231905847454326021,231942051403646103,214842914904450796,189269484055585551,236801032624987467,206922035346419139,235563889302917374,207465631724238506,229402985660583932,400124]) [e91] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e93 := cert (delta e18 4 16 [8126431,2991103,253951,131071,16381,8191,5119] [23928823,16252861,4194271,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 32505721 39 207022746482208640 [206839447864820660,188033931395468200,189264316376336679,232429633958486355,233157482056690443,214267338835251860,214958906976715792,231905873261632486,231919586998476315,233155076771056803,206955415641719829,206857212585800379,214874284212602732,207056573192954180,518561732]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e94 := cert (delta e18 4 16 [7535167,4194271,253951,131071,16381,8191,5119] [8126431,5200903,2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 15070333 37 188640457389254182 [188147091910853008,192818849846537547,188065262238744219,231922303927114528,210411743706475041,214248063528123502,214148856683295164,211201266583317435,211187157053322476,209971261293052268,206941924295855307,210493701326647821,188640864386204636,211102447998465418,31344145012731296]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e95 := cert (delta e18 4 16 [8126431,4194271,253951,131071,16381,8191,5119] [7535167,5200903,2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 16252861 44 210595172277153190 [236915683398130556,188775791576980545,213641057192150541,188742014818953027,189382724193534507,207022745995406445,188660124205281340,206939127090228538,206940918572030001,214758606075693543,236779810823179317,189264316615064842,207545121203940951,188149507344502370,188149494705353308,228790804880959588,191805653145190306,188778610921846623,207531091848472941,66662]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e96 := cert (delta e18 4 16 [4194271,253951,131071,16381,8191,5119] [2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 4194271 47 209491672059932536 [214233958230528802,188658167325043875,206955414188912937,170194002631004535,236182639139369199,188773363001777026,214250024386064901,209967959102864451,207551205370757403,236802941308975592,188556607673453650,228858983157997108,211319675145724588,236780190248199182,228793233849202460,14404486]) [e94,e95] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e97 := cert (delta e18 4 16 [8126431,7535167,253951,131071,16381,8191,5119] [5200903,4194271,2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 8126431 30 209985758167980520 [209988109092949612,214843304657904218,209988748754260107,235575719623066886,207054219852143632,235561938545106668,207022746409953675,206958798349952498,207037293925284951,228777236566397882,235575719623167963,209999396201388171,228777338875407218,18658222251]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e98 := cert (delta e18 4 16 [253951,131071,16381,8191,5119] [2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 4063201 49 188660126413985938 [188149505971982637,206853856459128706,209988738181581574,189250130636790315,189351691984283163,206922030764093835,209988738181348264,188558564310197774,193007446216256619,236295572588957931,235561094181794728,236692878854165162,207060332186453636,206851648418011430,228771696655352762,228858683546408704,188132594469439270,189386078676887044,214756422635125318,206834593327863428,228793224720766924,207465633900502252,207461008217942666,214755799761897068,188063085093037436,229571848955791168,207460392914602244,8]) [e96,e97] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e99 := cert (delta e18 4 16 [253951,131071,16381,8191,5119] [524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 2031601 60 170185473682415056 [232532122373628994,192923750458613007,214245777796135935,210591828850391331,236779810823179388,214233959742184282,214149311217617852,188640864387324171,214335439942332298,228872697669650756,206935749187391361,209987715167747842,188147089612582395,214828346012459176,188034766989560955,209982625474225665,231908198379030022,189162847780637031,207649944174089757,188678085005658260,188640938085848265,210493725573343383,207037293562487900,209988109093229548,206958705179733602,206839750145312139,11]) [e92,e93,e98] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e100 := cert (delta e18 4 16 [524287,429823,131071,16381,8191,5119] [4194271,3438583,2620927,1048573,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 4194289 42 232636132116595432 [207057522273085461,206955413777305964,211305646188913995,188558958598608939,211305648323372895,188147219613513824,211187171926043487,206935759295888096,209985460361704354,213638718914504007,188051158151918115,192210036428459728,206958706943292987,188558553836348295,209988722652972184,235561938542907542,213625144501853781,1856]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e101 := cert (delta e18 4 16 [16777183,4194271,524287,470947,131071,16381,8191,5119] [16249951,1048573,574801,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 16777183 40 232530790174146460 [210693464996393283,210493242378574035,206940916465502996,206938959175657750,211102512872273733,188640863714040675,233141130430352847,188065329305795733,189264314550530362,211207442133234039,188133505876671104,207043483959976594,188166822213555555,192398175052574812,86428419]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e102 := cert (delta e18 4 16 [4194271,524287,470947,131071,16381,8191,5119] [1048573,574801,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 8388541 35 206921564932961692 [192210088016190772,192210112303487547,207023670816672220,214842914961844587,237016770993311925,214944864572627338,210004633098034035,211102447639260908,228858656931554595,236695165128710020,206922176476341429,213627405935450758,209999458596134211,112262900786]) [e101] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e103 := cert (delta e18 4 16 [470947,131071,16381,8191,5119] [429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 470947 42 209988749510585128 [206958236758346036,209988722701961007,235562095192293812,191690925431340836,236915198044535355,191820159604177035,235561167829893867,192905886371894086,207022746470225452,236881346902425674,213625161601758596,235561146424494716,192905886371894086,189369141494455852,207040047485795979,8]) [e102] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e104 := cert (delta e18 4 16 [1048573,730111,524287,131071,16381,8191,5119] [4194271,2620927,574801,470947,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 4194289 50 169276606757108914 [210002289126637161,236306804727016316,232501101703313749,206935733597467989,231921847165294468,211322963963172874,188556761921274339,188558553487025506,188065903672088488,209968920757994421,188153253897957952,206854417291503981,236794306428036483,188778610879900042,209999396182679301,188778602105299892,189250132813572621,188067691224942171,66838]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e105 := cert (delta e18 4 16 [524287,131071,16381,8191,5119] [470947,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967] 524287 50 188640864450023464 [188756501362179466,214755939438763413,207060360483443204,236692878853886342,188062445482068363,233123704632612453,206857212273575596,233718504530944778,207663516393860002,189162847409223050,188132669932854975,207444105754985404,236170427127185546,191792485427708176,191792579692843599,232427698738283535,207466180252713232,191825975593710740,233123704676101851,228771683601616900,213644265728777122,207652698459165478,228788521417581140,214842923721080518,188034846007039940,214146989296055014,228776322005650460,207023595303314182,870997272335836]) [e104] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e106 := cert (delta e18 4 16 [16381,8191,5119] [94207,74167,63487,45631,26863,18541,9343,7873,3967] 131041 62 209495429551539136 [170492635811231632,214146989309643759,207059794951386476,192215584803338476,233164103519187519,206857145115529582,207632484909901606,188068084821426116,235561167833244028,233160759684608132,214349610002794156,188559493726031444,231417795145843468,207649406922075957,232549138875717098,192214712267787621,210699642700939443,206922098231189084,228974268019781974,192214713973140735,214857357561875968,189267686045646716,206935681363012275,210004641826912642,188034699932235884,188169242362506670,206856272696113275,206935746972443552,236086196536048557,206851570726776327,207649006031375272,231905780103418442,206854419772048876,235575574149901232,188051156394978916,214146597475426414,214335060389383196,14437100]) [e99,e100,e103,e105] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e107 := cert (delta e18 4 16 [63487,18541,8191,5119] [470947,262111,131071,94207,45631,16381,9343,7873,3967] 507889 41 232547737431895732 [231428546625120615,206939024831767093,231922303987628433,211102058355828033,206921706291448904,231431900695387408,214335517522114645,206935762187851401,214372113588382594,207057600686244867,213627342738158054,206834594051770156,206935762260028204,207530610771450376,213626938581919322,213624522422397916,66692]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e108 := cert (delta e18 4 16 [1048447,524287,253951,94207,18541,8191,5119] [507901,262111,131071,63487,45631,16381,9343,7873,3967] 1048447 50 188758865290956004 [211220529662522757,232344636705045920,236289397431782935,228777247499537835,209988174396410619,213638781737461191,188556672322105732,207059794952823598,231908131330098315,214335515708186428,206958234996149955,228858683466029637,188064870135179499,207646589742486579,236083519113961412,206922030764667716,188147091788002216,236083387114293003,206839346040400772,189162845958027052,213627343463194011,207632079385367492,207646586067749636,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e109 := cert (delta e18 4 16 [253951,94207,18541,8191,5119] [262111,131071,63487,45631,16381,9343,7873,3967] 507901 35 209985446839302388 [209985916770472197,231919587302432811,206938097595090843,207039655364330506,213638716435389722,189250132822009366,214979229729013479,188553474919752934,188169788737662003,207037226446438695,188166419490122372,236286508399931788,228788000752249612,207022717468768155,671805131204]) [e108] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e110 := cert (delta e18 4 16 [94207,18541,8191,5119] [131071,63487,45631,16381,9343,7873,3967] 188413 50 170345809966732660 [189284062281212505,209982547464141909,207039655312776706,188756438156560358,236779811123605293,207530611081991619,232548462300974168,209988670400127236,231919586998507676,214146579720292287,206851570134142340,206922202596056332,214964690635887430,188559101903764659,228776700786249477,207022720358873835,231905779974137540,188034871454901676,233123650505685382,228771698518566316,112011194180]) [e109] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e111 := cert (delta e18 4 16 [2373247,1048573,524287,262111,253951,131071,18541,8191,5119] [524221,507901,470947,94207,63487,45631,16381,9343,7873,3967] 2373247 69 210589631808798160 [213625133322283324,228777169195337276,214219926812858924,188674623740616645,207649565104997829,188149505900039018,214857347020287543,206922122107210390,206837399210880291,206921719039641075,206955951489620158,211304760307034667,207646599126205893,228875048213344874,171003245743574056,214843315491512697,210693462819005505,206938659484863267,206941845931685841,188640862279686231,188776181641195107,232344637118225157,214335504511540618,209988267996371456,207037230425722460,214148856612742298,206839346038106895,236881434326478430,231905780103084141,189249751816196205,188556672372262431,111968961687]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e112 := cert (delta e18 4 16 [1048573,524287,262111,253951,131071,18541,8191,5119] [524221,507901,470947,94207,63487,45631,16381,9343,7873,3967] 2097145 45 188169801859159378 [188136416494630636,210490747734034240,206955011482449531,236085792390243243,188556766214411715,188064859251268930,189269473472607915,211187081276974851,206853476913464240,214372751687936878,206839893791724099,192905910316538668,235561169695899291,189162845232899571,233256621793980939,188031971980372443,211325850433898631,188064859594145168,207060265136370664,231905847161519655,4032647882662]) [e111] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e113 := cert (delta e18 4 16 [2373247,524287,262111,253951,131071,18541,8191,5119] [1048573,524221,507901,470947,94207,63487,45631,16381,9343,7873,3967] 2373247 30 236692890079141564 [191822577285196964,192818849865214587,236912792942290299,206839346036662923,236779874262034444,188062445481840454,193045160784576843,235561172183085291,207465631704176420,231905009389829996,192818849928792064,214982009118937563,188033933261195372,193007446328594763,18668531932]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e114 := cert (delta e18 4 16 [262111,253951,131071,18541,8191,5119] [507901,470947,94207,63487,45631,16381,9343,7873,3967] 524221 43 188132670679224952 [207545030200434435,206839748378598506,236692890030050164,233036731589987188,189162673712194299,206834746012238757,188147091114213100,229602881810820556,236895868140406652,207663512825778496,228787996892174660,214335115118268292,206856271984332191,228788627665252772,206851648417465994,188132646069475648,236083387112853508,228787996774972196,188132646068869120,188170271670926619,188136405358776556,191822577286875136,2400783]) [e112,e113] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e115 := cert (delta e18 4 16 [507901,470947,253951,131071,18541,8191,5119] [262111,94207,63487,45631,16381,9343,7873,3967] 507901 40 211204571198738356 [231921849029714624,204007358316210471,214219928566075815,233124107632714677,206958798349999107,207037293915207435,171090643631353652,232548616145344593,207040049289717574,214233500743216982,209971180742401347,206856820519662476,209988749479800224,206840363996251100,206834280180528550,8]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e116 := cert (delta e18 4 16 [524287,470947,253951,131071,18541,8191,5119] [507901,262111,94207,63487,45631,16381,9343,7873,3967] 524287 34 189365861095528780 [209999396130844485,192296526571418966,233037123459612603,188147248568126331,206834279870026215,191805651293171494,206839919921139591,207037226448118311,236915198690946500,207531547150651035,236693203497104102,206851037465497414,213625162033606540,192210088056511844,191690925469422747,3111608895]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e117 := cert (delta e18 4 16 [1048447,524287,507901,253951,131071,18541,8191,5119] [470947,262111,94207,63487,45631,16381,9343,7873,3967] 1048447 39 232514747953467148 [211201199413841931,206839748382058352,206935666118895015,207042476422163608,231919431008890412,206840390098043542,231904935741738406,206854028364427078,214944420439895853,214843237189174246,207043338771129836,188034869600086196,228793625571242727,213638623622104484,189382733634290572,207462839142103371,206834737667811686,228790404403358212,207463685600032508,189365861334033776,228793625972717631,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e118 := cert (delta e18 4 16 [524287,253951,131071,18541,8191,5119] [507901,470947,262111,94207,63487,45631,16381,9343,7873,3967] 524287 30 207663516393860044 [188135388814613924,231908746675896603,236083856814481706,235564289810518348,191690089526201920,191820172585750252,207444110589167739,188135388814612490,191788805152226751,228771672457188543,231904909732552720,235561167839598795,206851033191100418,31355444679240988]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e119 := cert (delta e18 4 16 [253951,131071,18541,8191,5119] [94207,63487,45631,16381,9343,7873,3967] 253951 41 209968925593368484 [206922032517853574,188169643011052108,207551310053429823,235562016827023976,207056582012251246,206839918058217286,231905014157690668,240588285310755051,236083390661705711,209988749512324388,209999396182910246,228790429731727796,207022746478824412,188132669932854975,214146960351433192,191691003791775340,207444109794478251,228788625177552266,191826365954697596,228788623312044351,112011191804]) [e114,e115,e116,e117,e118] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e120 := cert (delta e18 4 16 [524221,262111,131071,18541,8191,5119] [470947,253951,94207,63487,45631,16381,9343,7873,3967] 524221 32 209999459320059124 [188640391773616544,206955013287795472,189281228088550767,188553880284672867,188064870133773190,233123715929715688,235564289466430564,207460405981734790,191803249555945586,228790404282529563,207460405981734796,233037059971991282,206853453642327940,5223186115628715]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e121 := cert (delta e18 4 16 [262111,131071,18541,8191,5119] [253951,94207,63487,45631,16381,9343,7873,3967] 262111 39 231919511157415828 [188654954459760021,206955884069788557,188132670675486051,231905847454379307,188136355949315883,207531390785212995,206853453693877670,207059955601369275,236083911586666436,207531390733144870,214979297259654560,228776699029091564,191688211273742662,214146960351424575,228771543968180668,188132646781273990,5237605545085324]) [e120] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e122 := cert (delta e18 4 16 [18541,8191,5119] [131071,94207,63487,45631,16381,9343,7873,3967] 148321 33 214148841758507404 [214146584112177236,188064859554198740,214371719890086189,188034856530993676,191687271026377702,193027765814240379,214335437656089579,207037226448718292,188064858890663660,214146579646686363,235561091331223676,231904933566302872,214944418265017204,206857212290094404,5225994164842154]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e123 := cert (delta e18 4 16 [18541,8191,5119] [63487,45631,16381,9343,7873,3967] 74161 47 231384032921200996 [214758227236664151,206922113038691091,188064870076666245,206854402416864723,235562016826785292,214958906976955959,206935757421374643,228771683601627118,231908287627005832,206857319692122164,235561172183355332,191803245525147044,188136434394048651,191690092012237036,228788627665522623,207460954057504124,207443953874029844,206834589293977898,1175261627456518]) [e110,e119,e121,e122] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e124 := cert (delta e18 4 16 [8191,5119] [26863,18541,16381,9343,7873,3967] 32761 38 214148841686049340 [209999406302916356,214981069160527730,188132670242229160,231908131389133287,188068257439123804,214758225008139046,231908772735697412,236693218411595402,191788805152273124,231919560870698139,228788627354793388,235563975890242940,207663527295863884,207022720367545580,193044520922499524,191791948387288300,229569108309009663,207466650437749802,18668219786]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e125 := cert (delta e18 4 16 [8191,5119] [9343,7873,3967] 16381 43 203859883843659856 [209971336995119170,214066646428851992,206955951430879810,236306809562632035,236083910991804999,207652373515003371,236170828328653610,188558553767241484,188031970114592967,206839922895496971,228771218174744726,213624217189514715,188132670242229160,189162673689855627,2499]) [e106,e107,e123,e124] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e126 := cert (delta e18 4 16 [2991103,2096893,1048447,524287,131071,11677,8191,5839] [1048573,730111,723973,362203,262111,253951,94207,63487,45631,16381,7873,5119,3967] 2991103 49 236306317835130034 [188559504658885269,170475645905575755,188657631171456039,210693464631645688,206955023819515040,189365871929051715,206851100662721319,213627341286651448,192210103907364262,189286802776643452,211220531419112331,236286508410193772,206941454110865566,210493247033964117,189264301447846160,207646589734407483,236083844230745348,24194417903228]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e127 := cert (delta e18 4 16 [1048447,524287,131071,11677,8191,5839] [730111,723973,362203,262111,253951,94207,63487,45631,16381,7873,5119,3967] 1048447 56 210408389477516008 [236895921054758326,192214818144564651,188135789947225359,191789768741725684,228788458239305031,206854482969854619,210493257252973190,214876688102576918,188773443492295011,192417833640944037,235575719623159107,191803249865470300,214233501229194939,188068631534483780,189351313232537512,188152861784278191,231919506811975917,191792485427947912,207669250039636815,206856374532664700,235561938544919978,214842834844115595,191788804507492396,207022746107436172,3109690820]) [e126] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e128 := cert (delta e18 4 16 [131071,11677,8191,5839] [362203,262111,253951,94207,63487,45631,16381,7873,5119,3967] 524281 42 210589412633687908 [214149311217608847,188147078497115445,214148869691864103,188147091122890004,207023125240947088,188169710079558831,214878176347950556,207022746116018547,214146906586972976,206958234994711431,192214737611837446,211187145865502895,192212831054787140,214355655348422019,213625066186405059,188135389457958772,236170505492968168,11108]) [e127] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e129 := cert (delta e18 4 16 [131071,11677,8191,5839] [94207,63487,45631,16381,7873,5119,3967] 131071 58 169254627692763880 [188068241786806749,235563887128134550,192819302696407515,235563964744932843,231907817801738175,189351365527103032,188135410821189280,225641663704061416,236780192181632823,231905925505538475,214355185424008798,188559112847582865,207023123065518957,228788520772568847,191803250288444967,203860811230665279,906837489921]) [e128] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e130 := cert (delta e18 4 16 [253951,11677,8191,5839] [131071,94207,63487,45631,16381,7873,5119,3967] 253951 52 203911438051567972 [214245688494318022,207054155284579714,192209642070258075,188147220330377247,228960697958977948,206839906853531564,207022746119473420,207042870037388960,214982008825244780,188775791577214005,189250132459212525,228790403609275461,189365797844765884,231908131019608935,1851]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e131 := cert (delta e18 4 16 [11677,8191,5839] [63487,45631,16381,7873,5119,3967] 93409 65 232500718841037544 [231409201619560741,214149311570614377,206840314656092469,214758203352291196,214978258531891708,228991107604892416,188068698714269211,231905847161514406,188136259870188916,237018246911960704,233039398197105598,206956058093121153,206935747010570325,213643863064393582,207545030222222787,207530544016551266,188559600082643438,193045058184627339,207060266899958811,206834123927440779,207037230667648006,8]) [e129,e130] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e132 := cert (delta e18 4 16 [131071,94207,63487,16381,8191,5839] [45631,11677,7873,5119,3967] 524281 48 232953956658850600 [188166900204890481,188660516136677836,206958877076673855,189163211726511915,231905949811585803,207054157378834246,214146597423678218,209988577211680100,214842912494201018,203909085663487580,210493557951369285,214944799613472098,228858682748885475,209987716971741141,211288641122749994,189351313949416196,213625133325368871,191788804509227552,214248061248892575,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e133 := cert (delta e18 4 16 [16381,8191,5839] [11677,7873,5119,3967] 32761 36 207023123065901278 [189371435831630907,236286506545820007,207463775168572580,189249727952213300,211325419806982539,189281162785080224,207037230800329923,206857223518604780,188147248640908586,188553474609017319,213625054959518908,228776698911852416,228776295965216667,206851050111831724,207663516393300136,191822577287115260,4032647882511]) [e132] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e134 := cert (delta e18 4 16 [8191,7129] [5839,5119,3967] 8191 47 189267618918208024 [188640835845858483,206935733889637006,192412596544818364,214372673323772955,188742014756754068,206854391472774717,189162691487290502,188067680643345855,213638627621259814,214979120539095334,206851033191107972,232346032504797700,206853853919511952,189249751816196386,188756501365595715,189385140784127277,189386078634656907,188068620601807755,206853853820724159,231905951633870734,207530546201700315,207444081515009636,188034778164000590]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e135 := cert (delta e18 4 16 [94207,62983,9343,8191,7873] [81919,20479,16381,7129,5839,5119,3967] 94207 55 225796821331392496 [209988268070213899,189249754001416796,207567661801788987,232615829317038176,207040584417606915,235578451593554336,214146581866718203,169263127776089866,188756512179185350,188556672683271045,206921719462672534,232545784141728778,228891972655411180,228858685711676229,235562005894350082,207443637441433635,211100098758432212,235562110067025998,870999044595099]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e136 := cert (delta e18 4 16 [131071,62983,9343,8191,7873] [94207,81919,20479,16381,7129,5839,5119,3967] 131071 67 206921706291451534 [228788533761357736,236895855812945128,232548459096126187,169258963894085397,214149322444208637,232427232532867852,233123629100364712,206839748631978135,231908133509166375,207037230425691285,214349610726431372,209985835937870036,189266651709372566,206839922814891123,231905847160393366,209968922622608775,207039657118186790,207545117211556148,189281164547317958,188556761870841795,233038995201518608,188147246340915526,189162843370245526,191808473904283917,232429660138667643,236272009165721444,188067680712450699,228793771153406038,231924656776371675,207060423611304039,236695153992630172,229467574473734188,236693216958714812,228788610251364740,191791634667544106,188169240660493191,4030834135852]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e137 := cert (delta e18 4 16 [62983,9343,8191,7873] [20479,16381,7129,5839,5119,3967] 62983 50 206939033792650576 [209988199910049861,211223844488796104,232429633958252864,210593866753950531,210493087888894040,211220541997629428,209970780164009876,210004641763096556,188064870135692780,206958850612364469,209999459318036235,236816862549158540,188167292388467588,206839910191402492,228872695062988095,209988278579304207,214981473316730384,193038882944046500,233245807591076763,236085792396908565,236901495434873644,188062586265901659,189365798319584998,191822579381883910,66687]) [e135,e136] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e138 := cert (delta e18 4 16 [524287,131071,94207,81919,9343,8191,7873] [262111,62983,20479,16381,7129,5839,5119,3967] 524287 45 232500496983044752 [188135856812977005,214842923732800360,228776777272293284,206840285681131498,207547457615037560,231919508635705892,214964544863127874,210002682771285826,213638691051345296,228858202396945276,214267666925849067,210002212477358380,206839750135849868,206854480723873672,192905886383876972,207043024899430491,188149494713752419]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e139 := cert (delta e18 4 16 [81919,9343,8191,7873] [62983,20479,16381,7129,5839,5119,3967] 81919 46 233143713951285844 [188065328995066588,231905875881844317,233039019075816075,233239699125288022,228793771160045446,188064859603981988,214149244148816782,188147087085085660,188671868005883025,188756512126895217,206922205187417613,206834279878158790,233225212336525318,207632158340960116,233123706792418196,209987706137851394,229501332333803834,193044588292415402,189249727932059019,214979188009030575,206840363994813764,31338971476364006]) [e138] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e140 := cert (delta e18 4 16 [131071,94207,9343,8191,7873] [81919,62983,20479,16381,7129,5839,5119,3967] 131071 40 214981081495630222 [214149311572342150,206955023819546325,231919508635705887,192435228259639618,206854469836936035,233036733763419531,231907819306155687,207043039827801987,206854415477549835,231908135746049404,210001811936307099,231905847141600362,207462813152326539,214874273627951462,193044587999642732,213625144498774335,86381948]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e141 := cert (delta e18 4 16 [16381,8191,7873] [9343,7129,5839,5119,3967] 16381 47 210493246712925448 [192297085541502536,231919560890565819,207565311220959046,209982558729590660,188065799488876731,188147141926469979,188062445502221601,189264300724225611,188068084799840367,188062989266230695,207037230741779494,188147089662963104,188064859614299266,188064870135732711,228771698960025459,192209489812796564,188553314333404059,228790404050678662,206851050245687787,229468512667110028,188132668075758188,214758225059650155,189162847417886660,228793224720859947,308]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e142 := cert (delta e18 4 16 [8191,7873] [7129,5839,5119,3967] 8191 48 210002936007535912 [188065733874918794,206839893791687781,192819369371939012,192905907668306331,189287442439883691,189286804279859811,207632080097440395,206839345262733596,192819302698358188,206851503258551679,206839346050377454,213625133363995076,206922191848225796,236779874301278758,231908602964839912,188034700162446884,236692750403333835,207669300106102652,206857145465179940,207669781493853860,207443936456658314,188135388792825866,192819302565772443,870527350990060]) [e137,e139,e140,e141] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e143 := cert (delta e18 4 16 [10159,9343,8191] [7873,7129,5839,5119,3967] 10159 57 203708372250699742 [188759193304856518,207040608733415499,188065261946528840,231908226372850384,207444092694624195,188559493432293296,232615852588382248,213625068010142961,189371503192954377,213625149345782085,207531457599786644,193044520931176244,189162691406670219,191803300293982911,51]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e144 := cert (delta e18 4 16 [16381,9343,8191] [10159,7873,7129,5839,5119,3967] 16381 37 236692891893073486 [211186702041711501,189162846038601958,189351374605622115,233144419548462507,188065418555271003,189351311055772197,189365796101006661,209987715167802267,214758225019284722,206955022017232642,231908601495169892,228771228341757116,207059403080208484,228788154994428556,192819369394323242,188132643892606875,145166253844059]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e145 := cert (delta e18 4 16 [16381,8191] [10159,9343,7873,7129,5839,5119,3967] 16381 35 207037230779857240 [236286493946782148,193007521809059206,207054156653849067,207444081556820900,236083390972706834,189162848083216732,228794095752551007,236303433554915108,207665932936237436,213624221654993276,213624217320152996,207460405994925338,192209942835463850,18668220004]) [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e146 := cert (delta e18 4 16 [8191] [7873,7129,5839,5119,3967] 8191 42 193038879077574688 [206851674537175515,188034874054428698,236901495543808779,191687270591411588,231904909751276463,188034869598646276,188164001167751043,231904987312383231,207461008216203292,207646588303379594,189387961531837508,236083519113874791,233123626328919436,229467470068765851,188034846081316010,207465634495325187,191820176524722332,228793626033183807,213626963979711596,3111370010]) [e143,e144,e145] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e147 := cert (delta e18 4 16 [] [3967] 4033 50 207652387251454948 [214233877688275754,207043510323238148,207463840512407696,206854493784327956,235561938542913831,188556774924901879,231908601094058727,191803232944825796,207465634543809867,232340287561728650,210490813038577815,228771226470607732,207652467537100072,188166421252366076,228788610251274267,206834110875238340,206955024677224870,188064859614636687,191691029894964723,231907806306486015,237505280795079430,207633043617375693,188164014206650220,192431939190566668,192819315678517276,870997533175276]) [e125,e131,e133,e134,e142,e146] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e148 := cert (unit [73,37,31,19] [61] 73 72 231382618945149736 [231383337283249009,209984896584917701,214354793241824494,232652905797095547,207056973841472584,188556605547106628,214264913887655013,188559598701953684,214842860171409622,228788001237099116,193042170248444188,206851661476465983,206854325858061236,236190737003125839,228858656638967056,214233498568339336,236779810819875812,207462812708356078,236780187829785632,207460862985453543,206857236578794796,189162835023688010,206857238401489197,228771700695435302,228771698518566316,66662]) [e90,e147] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e149 := cert (unit [37,31,19] [] 37 49 203993876829757672 [188031878822710702,211186701731346646,233124029338027587,228794255011818988,188068082943539108,188034783006363111,188034861365217489,188152313940807724,207042465880910397,207054153085738628,233279190431276060,207060332186952423,228777169217395052,207632105424734236,207054165685043396,192905910256020506,1851]) [e17,e148] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def e150 := cert (unit [] [] 19 36 233039008937987668 [236083910935068452,236811234843182972,231905780101406859,193038891654202300,206851672671666460,206851050474359420,207022746126103948,231936342469484996,192906928266239248,228787996774601355,189386078676894598,231908135611998951,236291732736332708,871062463737098]) [e149] ⟨by decide +kernel⟩

end CompressedFrontier

theorem certifiedFrontier {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [3, 7, 13, 23, 79, 157, 313] [2, 5, 11, 17] 19 → False :=
  CompressedFrontier.e150.refute C

end OMA.FiveFrontierR3H2R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H2_R1.H2 := by
  exact OMA.FiveFrontierR3H2R1H2.from_initial OMA.FiveFrontierR3H2R1H2.certifiedFrontier
