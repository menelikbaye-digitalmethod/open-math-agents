import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LucasPrimality


/-! Fermat factors from the published Keller/Cunningham tables. The modular traces, Lucas certificates and successor collisions are all checked by Lean. The ordinary-source square obstruction follows the merged reduction by @Dolcruz. -/

namespace FermatSeeds

lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a:ZMod m)^u=(v:ZMod m)) :
    let z := xs.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (u,v)
    (a:ZMod m)^z.1=(z.2:ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add,pow_mul,pow_two,init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (0,1) = (e,v)) :
    (a:ZMod m)^e=(v:ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h


lemma prime_certificate (n a : ℕ) (L : List (ℕ×ℕ×ℕ))
    (prod : (L.map (fun c => c.1^c.2.1)).prod=n-1)
    (ps : ∀ c∈L,c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)
    run (n-1)=(n-1,1) → (∀ c∈L, run ((n-1)/c.1)=((n-1)/c.1,c.2.2) ∧
      c.2.2%n≠1%n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a:ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [←prod] at hd
  obtain ⟨y,hy,hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace,diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
private lemma cert_2 : Nat.Prime 2 := by norm_num1
private lemma cert_3 : Nat.Prime 3 := by norm_num1
private lemma cert_5 : Nat.Prime 5 := by norm_num1
private lemma cert_7 : Nat.Prime 7 := by norm_num1
private lemma cert_11 : Nat.Prime 11 := by norm_num1
private lemma cert_13 : Nat.Prime 13 := by norm_num1
private lemma cert_17 : Nat.Prime 17 := by norm_num1
private lemma cert_19 : Nat.Prime 19 := by norm_num1
private lemma cert_23 : Nat.Prime 23 := by norm_num1
private lemma cert_29 : Nat.Prime 29 := by norm_num1
private lemma cert_37 : Nat.Prime 37 := by norm_num1
private lemma cert_41 : Nat.Prime 41 := by norm_num1
private lemma cert_47 : Nat.Prime 47 := by norm_num1
private lemma cert_53 : Nat.Prime 53 := by norm_num1
private lemma cert_59 : Nat.Prime 59 := by norm_num1
private lemma cert_67 : Nat.Prime 67 := by norm_num1
private lemma cert_73 : Nat.Prime 73 := by norm_num1
private lemma cert_79 : Nat.Prime 79 := by norm_num1
private lemma cert_83 : Nat.Prime 83 := by norm_num1
private lemma cert_101 : Nat.Prime 101 := by norm_num1
private lemma cert_103 : Nat.Prime 103 := by norm_num1
private lemma cert_113 : Nat.Prime 113 := by norm_num1
private lemma cert_131 : Nat.Prime 131 := by norm_num1
private lemma cert_137 : Nat.Prime 137 := by norm_num1
private lemma cert_139 : Nat.Prime 139 := by norm_num1
private lemma cert_149 : Nat.Prime 149 := by norm_num1
private lemma cert_157 : Nat.Prime 157 := by norm_num1
private lemma cert_181 : Nat.Prime 181 := by norm_num1
private lemma cert_193 : Nat.Prime 193 := by norm_num1
private lemma cert_199 : Nat.Prime 199 := by norm_num1
private lemma cert_223 : Nat.Prime 223 := by norm_num1
private lemma cert_251 : Nat.Prime 251 := by norm_num1
private lemma cert_263 : Nat.Prime 263 := by norm_num1
private lemma cert_293 : Nat.Prime 293 := by norm_num1
private lemma cert_331 : Nat.Prime 331 := by norm_num1
private lemma cert_373 : Nat.Prime 373 := by norm_num1
private lemma cert_379 : Nat.Prime 379 := by norm_num1
private lemma cert_431 : Nat.Prime 431 := by norm_num1
private lemma cert_439 : Nat.Prime 439 := by norm_num1
private lemma cert_449 : Nat.Prime 449 := by norm_num1
private lemma cert_503 : Nat.Prime 503 := by norm_num1
private lemma cert_563 : Nat.Prime 563 := by norm_num1
private lemma cert_719 : Nat.Prime 719 := by norm_num1
private lemma cert_809 : Nat.Prime 809 := by norm_num1
private lemma cert_1013 : Nat.Prime 1013 := by norm_num1
private lemma cert_1063 : Nat.Prime 1063 := by norm_num1
private lemma cert_1259 : Nat.Prime 1259 := by norm_num1
private lemma cert_1373 : Nat.Prime 1373 := by norm_num1
private lemma cert_1447 : Nat.Prime 1447 := by norm_num1
private lemma cert_1559 : Nat.Prime 1559 := by norm_num1
private lemma cert_1571 : Nat.Prime 1571 := by norm_num1
private lemma cert_1657 : Nat.Prime 1657 := by norm_num1
private lemma cert_1811 : Nat.Prime 1811 := by norm_num1
private lemma cert_2273 : Nat.Prime 2273 := by norm_num1
private lemma cert_2393 : Nat.Prime 2393 := by norm_num1
private lemma cert_3019 : Nat.Prime 3019 := by norm_num1
private lemma cert_3467 : Nat.Prime 3467 := by norm_num1
private lemma cert_4217 : Nat.Prime 4217 := by norm_num1
private lemma cert_4877 : Nat.Prime 4877 := by norm_num1
private lemma cert_5333 : Nat.Prime 5333 := by norm_num1
private lemma cert_6389 : Nat.Prime 6389 := by norm_num1
private lemma cert_9011 : Nat.Prime 9011 := by norm_num1
private lemma cert_10487 : Nat.Prime 10487 := by norm_num1
private lemma cert_11299 : Nat.Prime 11299 := by norm_num1
private lemma cert_11621 : Nat.Prime 11621 := by norm_num1
private lemma cert_13903 : Nat.Prime 13903 := by norm_num1
private lemma cert_14341 : Nat.Prime 14341 := by norm_num1
private lemma cert_15643 : Nat.Prime 15643 := by norm_num1
private lemma cert_16657 : Nat.Prime 16657 := by norm_num1
private lemma cert_16747 : Nat.Prime 16747 := by norm_num1
private lemma cert_16829 : Nat.Prime 16829 := by norm_num1
private lemma cert_17449 : Nat.Prime 17449 := by norm_num1
private lemma cert_18773 : Nat.Prime 18773 := by norm_num1
private lemma cert_22807 : Nat.Prime 22807 := by norm_num1
private lemma cert_23447 : Nat.Prime 23447 := by norm_num1
private lemma cert_26713 : Nat.Prime 26713 := by norm_num1
private lemma cert_27919 : Nat.Prime 27919 := by norm_num1
private lemma cert_30091 : Nat.Prime 30091 := by norm_num1
private lemma cert_30941 : Nat.Prime 30941 := by norm_num1
private lemma cert_33629 : Nat.Prime 33629 := by norm_num1
private lemma cert_37967 : Nat.Prime 37967 := by norm_num1
private lemma cert_52673 : Nat.Prime 52673 := by norm_num1
private lemma cert_55837 : Nat.Prime 55837 := by norm_num1
private lemma cert_57457 : Nat.Prime 57457 := by norm_num1
private lemma cert_65537 : Nat.Prime 65537 := by norm_num1
private lemma cert_75403 : Nat.Prime 75403 := by norm_num1
private lemma cert_81281 : Nat.Prime 81281 := by norm_num1
private lemma cert_93179 : Nat.Prime 93179 := by norm_num1
private lemma cert_114689 : Nat.Prime 114689 := by
  apply prime_certificate 114689 3 [(2,14,114688),(7,1,72185)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_7
private lemma cert_166571 : Nat.Prime 166571 := by
  apply prime_certificate 166571 2 [(2,1,166570),(5,1,36866),(16657,1,1024)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_16657
private lemma cert_291271 : Nat.Prime 291271 := by
  apply prime_certificate 291271 15 [(2,1,291270),(3,1,231486),(5,1,273041),(7,1,280894),(19,1,209492),(73,1,224145)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_19
  · exact cert_73
private lemma cert_335021 : Nat.Prime 335021 := by
  apply prime_certificate 335021 2 [(2,2,335020),(5,1,272349),(7,1,160448),(2393,1,12944)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_2393
private lemma cert_662003 : Nat.Prime 662003 := by
  apply prime_certificate 662003 2 [(2,1,662002),(11,1,97954),(30091,1,222286)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_30091
private lemma cert_974849 : Nat.Prime 974849 := by
  apply prime_certificate 974849 3 [(2,13,974848),(7,1,487579),(17,1,190050)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_17
private lemma cert_1001017 : Nat.Prime 1001017 := by
  apply prime_certificate 1001017 7 [(2,3,1001016),(3,2,841339),(13903,1,731247)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13903
private lemma cert_1028941 : Nat.Prime 1028941 := by
  apply prime_certificate 1028941 6 [(2,2,1028940),(3,1,605519),(5,1,878742),(11,1,911978),(1559,1,530442)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_11
  · exact cert_1559
private lemma cert_1567903 : Nat.Prime 1567903 := by
  apply prime_certificate 1567903 3 [(2,1,1567902),(3,1,1050597),(7,2,849340),(5333,1,969898)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_5333
private lemma cert_1863581 : Nat.Prime 1863581 := by
  apply prime_certificate 1863581 2 [(2,2,1863580),(5,1,1048712),(93179,1,1048576)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_93179
private lemma cert_1896229 : Nat.Prime 1896229 := by
  apply prime_certificate 1896229 2 [(2,2,1896228),(3,2,1634291),(52673,1,137776)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_52673
private lemma cert_2424833 : Nat.Prime 2424833 := by
  apply prime_certificate 2424833 3 [(2,16,2424832),(37,1,2139377)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_37
private lemma cert_2821517 : Nat.Prime 2821517 := by
  apply prime_certificate 2821517 2 [(2,2,2821516),(449,1,2204251),(1571,1,2248667)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_449
  · exact cert_1571
private lemma cert_2998279 : Nat.Prime 2998279 := by
  apply prime_certificate 2998279 3 [(2,1,2998278),(3,2,2714024),(166571,1,642498)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_166571
private lemma cert_3350209 : Nat.Prime 3350209 := by
  apply prime_certificate 3350209 13 [(2,6,3350208),(3,1,2566014),(17449,1,2483110)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17449
private lemma cert_3495253 : Nat.Prime 3495253 := by
  apply prime_certificate 3495253 2 [(2,2,3495252),(3,1,2427770),(291271,1,4096)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_291271
private lemma cert_3653777 : Nat.Prime 3653777 := by
  apply prime_certificate 3653777 3 [(2,4,3653776),(7,1,232716),(17,1,34002),(19,1,1732472),(101,1,1392949)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_17
  · exact cert_19
  · exact cert_101
private lemma cert_3972019 : Nat.Prime 3972019 := by
  apply prime_certificate 3972019 2 [(2,1,3972018),(3,1,1262316),(662003,1,64)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_662003
private lemma cert_4789471 : Nat.Prime 4789471 := by
  apply prime_certificate 4789471 6 [(2,1,4789470),(3,1,1386075),(5,1,4697908),(7,1,3733363),(22807,1,3478857)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_22807
private lemma cert_5235749 : Nat.Prime 5235749 := by
  apply prime_certificate 5235749 2 [(2,2,5235748),(7,2,3178977),(26713,1,2274797)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_26713
private lemma cert_6700417 : Nat.Prime 6700417 := by
  apply prime_certificate 6700417 5 [(2,7,6700416),(3,1,660974),(17449,1,1909498)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17449
private lemma cert_13631489 : Nat.Prime 13631489 := by
  apply prime_certificate 13631489 15 [(2,20,13631488),(13,1,5216385)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_13
private lemma cert_13981013 : Nat.Prime 13981013 := by
  apply prime_certificate 13981013 2 [(2,2,13981012),(3495253,1,16)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_3495253
private lemma cert_27536591 : Nat.Prime 27536591 := by
  apply prime_certificate 27536591 11 [(2,1,27536590),(5,1,17695909),(431,1,18907095),(6389,1,25461874)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_431
  · exact cert_6389
private lemma cert_27962027 : Nat.Prime 27962027 := by
  apply prime_certificate 27962027 2 [(2,1,27962026),(13981013,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_13981013
private lemma cert_63766529 : Nat.Prime 63766529 := by
  apply prime_certificate 63766529 13 [(2,16,63766528),(7,1,59264981),(139,1,36823255)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_139
private lemma cert_167772161 : Nat.Prime 167772161 := by
  apply prime_certificate 167772161 3 [(2,25,167772160),(5,1,124765)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_5
private lemma cert_611065913 : Nat.Prime 611065913 := by
  apply prime_certificate 611065913 3 [(2,3,611065912),(1013,1,340408484),(75403,1,306963438)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_1013
  · exact cert_75403
private lemma cert_825753601 : Nat.Prime 825753601 := by
  apply prime_certificate 825753601 23 [(2,19,825753600),(3,2,769286199),(5,2,50952529),(7,1,709772069)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
private lemma cert_1214251009 : Nat.Prime 1214251009 := by
  apply prime_certificate 1214251009 7 [(2,21,1214251008),(3,1,1178454085),(193,1,566651089)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_193
private lemma cert_2404314443 : Nat.Prime 2404314443 := by
  apply prime_certificate 2404314443 2 [(2,1,2404314442),(251,1,1613899799),(4789471,1,2092616710)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_251
  · exact cert_4789471
private lemma cert_3853149761 : Nat.Prime 3853149761 := by
  apply prime_certificate 3853149761 6 [(2,6,3853149760),(5,1,2694843562),(719,1,803003822),(16747,1,3140195378)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_719
  · exact cert_16747
private lemma cert_4442124751 : Nat.Prime 4442124751 := by
  apply prime_certificate 4442124751 3 [(2,1,4442124750),(3,1,3901533633),(5,3,999829107),(7,1,1136762870),(59,1,3540076020),(14341,1,3256346015)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_59
  · exact cert_14341
private lemma cert_6487031809 : Nat.Prime 6487031809 := by
  apply prime_certificate 6487031809 7 [(2,14,6487031808),(3,2,370700344),(29,1,1706837087),(37,1,2803872759),(41,1,2843121849)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29
  · exact cert_37
  · exact cert_41
private lemma cert_14425886659 : Nat.Prime 14425886659 := by
  apply prime_certificate 14425886659 2 [(2,1,14425886658),(3,1,4763228115),(2404314443,1,64)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_2404314443
private lemma cert_18533742247 : Nat.Prime 18533742247 := by
  apply prime_certificate 18533742247 6 [(2,1,18533742246),(3,3,17436423204),(181,1,4318986892),(1896229,1,16378712013)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_181
  · exact cert_1896229
private lemma cert_28851773317 : Nat.Prime 28851773317 := by
  apply prime_certificate 28851773317 5 [(2,2,28851773316),(3,1,7250530766),(2404314443,1,244140625)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_2404314443
private lemma cert_38222840587 : Nat.Prime 38222840587 := by
  apply prime_certificate 38222840587 3 [(2,1,38222840586),(3,1,37992920057),(7,1,27495879404),(67,1,5261433763),(439,1,23809751133),(30941,1,9326614050)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_67
  · exact cert_439
  · exact cert_30941
private lemma cert_70525124609 : Nat.Prime 70525124609 := by
  apply prime_certificate 70525124609 3 [(2,21,70525124608),(33629,1,41758406289)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_33629
private lemma cert_231828638827 : Nat.Prime 231828638827 := by
  apply prime_certificate 231828638827 3 [(2,1,231828638826),(3,1,220596364139),(29,1,105702497580),(139,1,89981218114),(2273,1,158396879870),(4217,1,67309039783)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29
  · exact cert_139
  · exact cert_2273
  · exact cert_4217
private lemma cert_341852523707 : Nat.Prime 341852523707 := by
  apply prime_certificate 341852523707 2 [(2,1,341852523706),(809,1,285288176340),(9011,1,261713209027),(23447,1,22696293337)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_809
  · exact cert_9011
  · exact cert_23447
private lemma cert_733985329951 : Nat.Prime 733985329951 := by
  apply prime_certificate 733985329951 3 [(2,1,733985329950),(3,3,121059197047),(5,2,293050088226),(23,1,701645120815),(37,1,158838027835),(131,1,105463863131),(4877,1,610555761010)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23
  · exact cert_37
  · exact cert_131
  · exact cert_4877
private lemma cert_1069660739759 : Nat.Prime 1069660739759 := by
  apply prime_certificate 1069660739759 17 [(2,1,1069660739758),(13,1,1144950070),(73,1,1061627935906),(563,1,368040485674),(1001017,1,50491089679)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_73
  · exact cert_563
  · exact cert_1001017
private lemma cert_2748779069441 : Nat.Prime 2748779069441 := by
  apply prime_certificate 2748779069441 3 [(2,39,2748779069440),(5,1,319891390327)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_5
private lemma cert_4485296422913 : Nat.Prime 4485296422913 := by
  apply prime_certificate 4485296422913 3 [(2,23,4485296422912),(503,1,632022860276),(1063,1,668862236023)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_503
  · exact cert_1063
private lemma cert_6597069766657 : Nat.Prime 6597069766657 := by
  apply prime_certificate 6597069766657 5 [(2,41,6597069766656),(3,1,2000779854491)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_3
private lemma cert_12704513261569 : Nat.Prime 12704513261569 := by
  apply prime_certificate 12704513261569 11 [(2,33,12704513261568),(3,1,12374367498982),(17,1,52898938205),(29,1,11634122167594)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_29
private lemma cert_12810187352747 : Nat.Prime 12810187352747 := by
  apply prime_certificate 12810187352747 2 [(2,1,12810187352746),(7,2,8277357376929),(47,1,3745599354904),(101,1,11745341365340),(27536591,1,90982695622)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_47
  · exact cert_101
  · exact cert_27536591
private lemma cert_13562889751591 : Nat.Prime 13562889751591 := by
  apply prime_certificate 13562889751591 6 [(2,1,13562889751590),(3,1,4765861943083),(5,1,601171651600),(503,1,1996861145169),(15643,1,1205480546483),(57457,1,2259943784594)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_503
  · exact cert_15643
  · exact cert_57457
private lemma cert_25409026523137 : Nat.Prime 25409026523137 := by
  apply prime_certificate 25409026523137 5 [(2,34,25409026523136),(3,1,21491292258933),(17,1,9336019829233),(29,1,6002999543950)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_29
private lemma cert_31065037602817 : Nat.Prime 31065037602817 := by
  apply prime_certificate 31065037602817 5 [(2,19,31065037602816),(3,1,8563864821674),(7,1,8857347445025),(2821517,1,23804604093954)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_2821517
private lemma cert_46179488366593 : Nat.Prime 46179488366593 := by
  apply prime_certificate 46179488366593 11 [(2,41,46179488366592),(3,1,14020222384135),(7,1,31432408609832)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
private lemma cert_67280421310721 : Nat.Prime 67280421310721 := by
  apply prime_certificate 67280421310721 3 [(2,8,67280421310720),(5,1,8348471219631),(47,1,29801263682154),(373,1,65541179653181),(2998279,1,61150258807256)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_47
  · exact cert_373
  · exact cert_2998279
private lemma cert_76861124116481 : Nat.Prime 76861124116481 := by
  apply prime_certificate 76861124116481 7 [(2,29,76861124116480),(5,1,47448897746057),(11,1,71820532247742),(19,1,10224199824825),(137,1,7802281065447)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_19
  · exact cert_137
private lemma cert_116503103764643 : Nat.Prime 116503103764643 := by
  apply prime_certificate 116503103764643 2 [(2,1,116503103764642),(7,1,10593569056013),(449,1,12829831376547),(18533742247,1,65489195555553)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_449
  · exact cert_18533742247
private lemma cert_133627050692153 : Nat.Prime 133627050692153 := by
  apply prime_certificate 133627050692153 3 [(2,3,133627050692152),(19,1,133113435492595),(23,1,50127744365346),(38222840587,1,121489651625876)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_23
  · exact cert_38222840587
private lemma cert_151413703311361 : Nat.Prime 151413703311361 := by
  apply prime_certificate 151413703311361 33 [(2,30,151413703311360),(3,1,131986062678402),(5,1,22352082704716),(7,1,70369557975742),(17,1,137253377574387),(79,1,146333068850969)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_17
  · exact cert_79
private lemma cert_206487726925483 : Nat.Prime 206487726925483 := by
  apply prime_certificate 206487726925483 2 [(2,1,206487726925482),(3,2,2152959480421),(18773,1,204828111120102),(611065913,1,51630314293860)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_18773
  · exact cert_611065913
private lemma cert_640126220763137 : Nat.Prime 640126220763137 := by
  apply prime_certificate 640126220763137 3 [(2,32,640126220763136),(103,1,243907819851716),(1447,1,205970114584614)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_103
  · exact cert_1447
private lemma cert_1095981164658689 : Nat.Prime 1095981164658689 := by
  apply prime_certificate 1095981164658689 3 [(2,33,1095981164658688),(7,1,752621836606710),(11,1,113738801662609),(1657,1,891046064145297)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_11
  · exact cert_1657
private lemma cert_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply prime_certificate 1238926361552897 3 [(2,11,1238926361552896),(157,1,196133765836405),(3853149761,1,437771075092802)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_157
  · exact cert_3853149761
private lemma cert_2405286912458753 : Nat.Prime 2405286912458753 := by
  apply prime_certificate 2405286912458753 3 [(2,31,2405286912458752),(7,1,1913725497003471),(53,1,1997065257430779),(3019,1,513594600330589)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_53
  · exact cert_3019
private lemma cert_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply prime_certificate 59649589127497217 3 [(2,9,59649589127497216),(116503103764643,1,20416608684428934)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_116503103764643
private lemma cert_69545110012857251 : Nat.Prime 69545110012857251 := by
  apply prime_certificate 69545110012857251 2 [(2,1,69545110012857250),(5,3,49781827165829672),(379,1,47745812041666411),(733985329951,1,27989695700639729)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_379
  · exact cert_733985329951
private lemma cert_204393464266227713 : Nat.Prime 204393464266227713 := by
  apply prime_certificate 204393464266227713 3 [(2,27,204393464266227712),(7,2,13657310758167694),(131,2,100538011925228750),(1811,1,134785283643729755)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_131
  · exact cert_1811
private lemma cert_1529992420282859521 : Nat.Prime 1529992420282859521 := by
  apply prime_certificate 1529992420282859521 11 [(2,45,1529992420282859520),(3,1,736595330246504777),(5,1,1525608203371093425),(13,1,438648475791838769),(223,1,1308462690926039157)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_13
  · exact cert_223
private lemma cert_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  apply prime_certificate 2663848877152141313 3 [(2,17,2663848877152141312),(19,1,1712054958658763820),(1069660739759,1,2177351900160986599)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_1069660739759
private lemma cert_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  apply prime_certificate 4179340454199820289 3 [(2,57,4179340454199820288),(29,1,4085804930199681271)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_29
private lemma cert_74201307460556292097 : Nat.Prime 74201307460556292097 := by
  apply prime_certificate 74201307460556292097 5 [(2,54,74201307460556292096),(3,1,1646086690666706746),(1373,1,42382477636187656122)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1373
private lemma cert_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  apply prime_certificate 219055085875300925441 3 [(2,61,219055085875300925440),(5,1,104964652743922218297),(19,1,30187677327898474062)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_19

private lemma node_rules {A B k b : ℕ} {S : Finset ℕ}
    (hS : ∀ q∈S,q.Prime ∧ 3<q)
    (balance : (A*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q) :
    (∀ r : ℕ, r.Prime → 3<r → (r∣A ∨ r∣B) → r∈S) ∧
    (∀ q∈S, ∀ r : ℕ, r.Prime → 3<r → r∣q+1 → r∈S) ∧
    (∀ q∈S, ∀ r : ℕ, r.Prime → 3<r → ¬r^2∣q+1) ∧
    (∀ q∈S, ∀ v∈S, q≠v → ∀ r : ℕ, r.Prime → 3<r → r∣q+1 → r∣v+1 → False) := by
  have force {r : ℕ} (hr : r.Prime) (r3 : 3<r) (hd : r∣(A*B)*∏q∈S,(q+1)) : r∈S := by
    have cop := (((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_right b)
    obtain ⟨p,hp,d⟩ := (hr.prime.dvd_finsetProd_iff id).mp (cop.dvd_of_dvd_mul_left (hd.trans balance))
    exact ((Nat.prime_dvd_prime_iff_eq hr (hS p hp).1).mp d) ▸ hp
  have nodup {r : ℕ} (hr : r.Prime) (r3 : 3<r) (dd : r^2 ∣ ∏q∈S,(q+1)) : False := by
    have cop := (((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_right b)
    have sq : Squarefree (∏q∈S,q) := Finset.squarefree_prod_of_pairwise_isCoprime (by
      intro i hi j hj ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS i hi).1 (hS j hj).1).mpr ne))
      (fun i hi => (hS i hi).1.prime.squarefree)
    have div := (cop.pow_left 2).dvd_of_dvd_mul_left ((dd.mul_left (A*B)).trans balance)
    exact Nat.squarefree_iff_prime_squarefree.mp sq r hr (by simpa [pow_two] using div)
  refine ⟨fun r hr h3 h => force hr h3 ((h.elim (fun d => d.mul_right B) (fun d => d.mul_left A)).mul_right _),
    fun q hq r hr h3 hd => force hr h3 ((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _),
    fun q hq r hr h3 dd => nodup hr h3 (dd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)),?_⟩
  intro q hq v hv ne r hr h3 hqv hvv
  apply nodup hr h3
  rw [← Finset.mul_prod_erase _ _ hq,← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ne.symm,hv⟩),←mul_assoc,pow_two]
  exact (mul_dvd_mul hqv hvv).mul_right _

private lemma fermat_factor {r u : ℕ}
    (trace : ((2^u:ℕ).bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
       (z.1*2+b.toNat,(z.2*z.2*(if b then 2 else 1))%r)) (0,1) = (2^u,r-1)))
    (r0 : 0<r) : r∣2^(2^u)+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,eval_power trace,←Nat.cast_add,Nat.sub_add_cancel r0,ZMod.natCast_self]
/-- Fermat index u corresponds to t=u-3 in the challenge. -/
theorem checked_fermat_levels (u : ℕ) (selected : u∈({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ)) (S : Finset ℕ)
    (hS : ∀ q∈S,q.Prime ∧ 3<q) (k : ℕ) :
    ¬ ((2^(2^u)+1)*(3^764+1)*(∏q∈S,(q+1)))∣2^k*3^764*∏q∈S,q := by
  intro balance
  obtain ⟨root,edge,sq,clash⟩ := node_rules hS balance
  simp only [Finset.mem_insert,Finset.mem_singleton] at selected
  rcases selected with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n65537 := root 65537 cert_65537 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n331 := edge 65537 n65537 331 cert_331 (by decide) (by decide)
    have n83 := edge 331 n331 83 cert_83 (by decide) (by decide)
    exact clash 41 n41 83 n83 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n6700417 := root 6700417 cert_6700417 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n3350209 := edge 6700417 n6700417 3350209 cert_3350209 (by decide) (by decide)
    have n335021 := edge 3350209 n3350209 335021 cert_335021 (by decide) (by decide)
    have n55837 := edge 335021 n335021 55837 cert_55837 (by decide) (by decide)
    have n27919 := edge 55837 n55837 27919 cert_27919 (by decide) (by decide)
    exact clash 3350209 n3350209 27919 n27919 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n67280421310721 := root 67280421310721 cert_67280421310721 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n1863581 := edge 67280421310721 n67280421310721 1863581 cert_1863581 (by decide) (by decide)
    exact clash 41 n41 1863581 n1863581 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n59649589127497217 := root 59649589127497217 cert_59649589127497217 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n13562889751591 := edge 59649589127497217 n59649589127497217 13562889751591 cert_13562889751591 (by decide) (by decide)
    have n37967 := edge 13562889751591 n13562889751591 37967 cert_37967 (by decide) (by decide)
    exact clash 41 n41 37967 n37967 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n1238926361552897 := root 1238926361552897 cert_1238926361552897 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n206487726925483 := edge 1238926361552897 n1238926361552897 206487726925483 cert_206487726925483 (by decide) (by decide)
    have n11621 := edge 206487726925483 n206487726925483 11621 cert_11621 (by decide) (by decide)
    have n4442124751 := edge 206487726925483 n206487726925483 4442124751 cert_4442124751 (by decide) (by decide)
    exact clash 11621 n11621 4442124751 n4442124751 (by decide) 13 cert_13 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n2424833 := root 2424833 cert_2424833 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n1259 := edge 2424833 n2424833 1259 cert_1259 (by decide) (by decide)
    exact clash 41 n41 1259 n1259 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n6487031809 := root 6487031809 cert_6487031809 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 6487031809 n6487031809 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n974849 := root 974849 cert_974849 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    exact sq 974849 n974849 5 cert_5 (by decide) (by decide)
  · have n114689 := root 114689 cert_114689 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n63766529 := root 63766529 cert_63766529 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    exact clash 114689 n114689 63766529 n63766529 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n2663848877152141313 := root 2663848877152141313 cert_2663848877152141313 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n83 := edge 2663848877152141313 n2663848877152141313 83 cert_83 (by decide) (by decide)
    exact clash 41 n41 83 n83 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n1214251009 := root 1214251009 cert_1214251009 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 1214251009 n1214251009 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n825753601 := root 825753601 cert_825753601 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n113 := edge 825753601 n825753601 113 cert_113 (by decide) (by decide)
    have n19 := edge 113 n113 19 cert_19 (by decide) (by decide)
    have n3653777 := edge 825753601 n825753601 3653777 cert_3653777 (by decide) (by decide)
    have n149 := edge 3653777 n3653777 149 cert_149 (by decide) (by decide)
    exact clash 19 n19 149 n149 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n31065037602817 := root 31065037602817 cert_31065037602817 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n67 := edge 31065037602817 n31065037602817 67 cert_67 (by decide) (by decide)
    have n231828638827 := edge 31065037602817 n31065037602817 231828638827 cert_231828638827 (by decide) (by decide)
    have n1028941 := edge 231828638827 n231828638827 1028941 cert_1028941 (by decide) (by decide)
    exact clash 67 n67 1028941 n1028941 (by decide) 17 cert_17 (by decide) (by decide) (by decide)
  · have n13631489 := root 13631489 cert_13631489 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n16829 := edge 13631489 n13631489 16829 cert_16829 (by decide) (by decide)
    exact clash 13631489 n13631489 16829 n16829 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n70525124609 := root 70525124609 cert_70525124609 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n3467 := edge 70525124609 n70525124609 3467 cert_3467 (by decide) (by decide)
    exact sq 3467 n3467 17 cert_17 (by decide) (by decide)
  · have n4485296422913 := root 4485296422913 cert_4485296422913 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n10487 := edge 4485296422913 n4485296422913 10487 cert_10487 (by decide) (by decide)
    have n81281 := edge 4485296422913 n4485296422913 81281 cert_81281 (by decide) (by decide)
    exact clash 10487 n10487 81281 n81281 (by decide) 19 cert_19 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n167772161 := root 167772161 cert_167772161 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n27962027 := edge 167772161 n167772161 27962027 cert_27962027 (by decide) (by decide)
    have n103 := edge 27962027 n27962027 103 cert_103 (by decide) (by decide)
    have n13 := edge 103 n103 13 cert_13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n204393464266227713 := root 204393464266227713 cert_204393464266227713 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n293 := edge 204393464266227713 n204393464266227713 293 cert_293 (by decide) (by decide)
    exact clash 41 n41 293 n293 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n76861124116481 := root 76861124116481 cert_76861124116481 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n12810187352747 := edge 76861124116481 n76861124116481 12810187352747 cert_12810187352747 (by decide) (by decide)
    have n37 := edge 12810187352747 n12810187352747 37 cert_37 (by decide) (by decide)
    have n19 := edge 37 n37 19 cert_19 (by decide) (by decide)
    have n28851773317 := edge 12810187352747 n12810187352747 28851773317 cert_28851773317 (by decide) (by decide)
    have n14425886659 := edge 28851773317 n28851773317 14425886659 cert_14425886659 (by decide) (by decide)
    exact clash 19 n19 14425886659 n14425886659 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n151413703311361 := root 151413703311361 cert_151413703311361 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n251 := edge 151413703311361 n151413703311361 251 cert_251 (by decide) (by decide)
    exact clash 41 n41 251 n251 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n2405286912458753 := root 2405286912458753 cert_2405286912458753 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n133627050692153 := edge 2405286912458753 n2405286912458753 133627050692153 cert_133627050692153 (by decide) (by decide)
    have n199 := edge 133627050692153 n133627050692153 199 cert_199 (by decide) (by decide)
    exact sq 199 n199 5 cert_5 (by decide) (by decide)
  · have n1095981164658689 := root 1095981164658689 cert_1095981164658689 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n640126220763137 := root 640126220763137 cert_640126220763137 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n3972019 := edge 640126220763137 n640126220763137 3972019 cert_3972019 (by decide) (by decide)
    exact clash 1095981164658689 n1095981164658689 3972019 n3972019 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n25409026523137 := root 25409026523137 cert_25409026523137 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n12704513261569 := edge 25409026523137 n25409026523137 12704513261569 cert_12704513261569 (by decide) (by decide)
    have n13 := edge 12704513261569 n12704513261569 13 cert_13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n2748779069441 := root 2748779069441 cert_2748779069441 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 2748779069441 n2748779069441 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n6597069766657 := root 6597069766657 cert_6597069766657 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 6597069766657 n6597069766657 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n46179488366593 := root 46179488366593 cert_46179488366593 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n263 := edge 46179488366593 n46179488366593 263 cert_263 (by decide) (by decide)
    exact clash 46179488366593 n46179488366593 263 n263 (by decide) 11 cert_11 (by decide) (by decide) (by decide)
  · have n1529992420282859521 := root 1529992420282859521 cert_1529992420282859521 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n69545110012857251 := edge 1529992420282859521 n1529992420282859521 69545110012857251 cert_69545110012857251 (by decide) (by decide)
    have n341852523707 := edge 69545110012857251 n69545110012857251 341852523707 cert_341852523707 (by decide) (by decide)
    have n5235749 := edge 341852523707 n341852523707 5235749 cert_5235749 (by decide) (by decide)
    exact sq 5235749 n5235749 5 cert_5 (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n74201307460556292097 := root 74201307460556292097 cert_74201307460556292097 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n1567903 := edge 74201307460556292097 n74201307460556292097 1567903 cert_1567903 (by decide) (by decide)
    have n13 := edge 1567903 n1567903 13 cert_13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 cert_7 (by decide) (by decide) (by decide)
  · have n4179340454199820289 := root 4179340454199820289 cert_4179340454199820289 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n11299 := edge 4179340454199820289 n4179340454199820289 11299 cert_11299 (by decide) (by decide)
    exact clash 4179340454199820289 n4179340454199820289 11299 n11299 (by decide) 5 cert_5 (by decide) (by decide) (by decide)
  · have n41 := root 41 cert_41 (by decide) (Or.inr (by decide +kernel))
    have n219055085875300925441 := root 219055085875300925441 cert_219055085875300925441 (by decide) (Or.inl (fermat_factor (by decide +kernel) (by decide)))
    have n139 := edge 219055085875300925441 n219055085875300925441 139 cert_139 (by decide) (by decide)
    exact clash 41 n41 139 n139 (by decide) 7 cert_7 (by decide) (by decide) (by decide)

private lemma mixed_factor {r e : ℕ}
    (trace : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
       (z.1*2+b.toNat,(z.2*z.2*(if b then 2 else 1))%r)) (0,1) = (e,r-1))
    (r0 : 0<r) : r∣2^e+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,eval_power trace,←Nat.cast_add,Nat.sub_add_cancel r0,ZMod.natCast_self]

private lemma root_meets_edge {A B k b r q : ℕ} {S : Finset ℕ}
    (hS : ∀ q∈S,q.Prime ∧ 3<q)
    (balance : (A*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q)
    (hr : r.Prime) (r3 : 3<r) (rd : r∣B) (hq : q∈S) (edge : r∣q+1) : False := by
  have cop := (((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_right b)
  have sq : Squarefree (∏q∈S,q) := Finset.squarefree_prod_of_pairwise_isCoprime (by
    intro i hi j hj ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS i hi).1 (hS j hj).1).mpr ne))
    (fun i hi => (hS i hi).1.prime.squarefree)
  have two := (mul_dvd_mul (rd.mul_left A) (edge.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq))).trans balance
  exact Nat.squarefree_iff_prime_squarefree.mp sq r hr ((cop.mul_left cop).dvd_of_dvd_mul_left two)
private lemma prime_m2 : Nat.Prime 2 := by norm_num1
private lemma prime_m3 : Nat.Prime 3 := by norm_num1
private lemma prime_m5 : Nat.Prime 5 := by norm_num1
private lemma prime_m7 : Nat.Prime 7 := by norm_num1
private lemma prime_m11 : Nat.Prime 11 := by norm_num1
private lemma prime_m13 : Nat.Prime 13 := by norm_num1
private lemma prime_m17 : Nat.Prime 17 := by norm_num1
private lemma prime_m19 : Nat.Prime 19 := by norm_num1
private lemma prime_m23 : Nat.Prime 23 := by norm_num1
private lemma prime_m29 : Nat.Prime 29 := by norm_num1
private lemma prime_m31 : Nat.Prime 31 := by norm_num1
private lemma prime_m37 : Nat.Prime 37 := by norm_num1
private lemma prime_m41 : Nat.Prime 41 := by norm_num1
private lemma prime_m43 : Nat.Prime 43 := by norm_num1
private lemma prime_m47 : Nat.Prime 47 := by norm_num1
private lemma prime_m59 : Nat.Prime 59 := by norm_num1
private lemma prime_m67 : Nat.Prime 67 := by norm_num1
private lemma prime_m71 : Nat.Prime 71 := by norm_num1
private lemma prime_m73 : Nat.Prime 73 := by norm_num1
private lemma prime_m79 : Nat.Prime 79 := by norm_num1
private lemma prime_m83 : Nat.Prime 83 := by norm_num1
private lemma prime_m89 : Nat.Prime 89 := by norm_num1
private lemma prime_m97 : Nat.Prime 97 := by norm_num1
private lemma prime_m101 : Nat.Prime 101 := by norm_num1
private lemma prime_m103 : Nat.Prime 103 := by norm_num1
private lemma prime_m107 : Nat.Prime 107 := by norm_num1
private lemma prime_m109 : Nat.Prime 109 := by norm_num1
private lemma prime_m113 : Nat.Prime 113 := by norm_num1
private lemma prime_m131 : Nat.Prime 131 := by norm_num1
private lemma prime_m137 : Nat.Prime 137 := by norm_num1
private lemma prime_m139 : Nat.Prime 139 := by norm_num1
private lemma prime_m163 : Nat.Prime 163 := by norm_num1
private lemma prime_m167 : Nat.Prime 167 := by norm_num1
private lemma prime_m173 : Nat.Prime 173 := by norm_num1
private lemma prime_m179 : Nat.Prime 179 := by norm_num1
private lemma prime_m181 : Nat.Prime 181 := by norm_num1
private lemma prime_m193 : Nat.Prime 193 := by norm_num1
private lemma prime_m197 : Nat.Prime 197 := by norm_num1
private lemma prime_m199 : Nat.Prime 199 := by norm_num1
private lemma prime_m223 : Nat.Prime 223 := by norm_num1
private lemma prime_m233 : Nat.Prime 233 := by norm_num1
private lemma prime_m257 : Nat.Prime 257 := by norm_num1
private lemma prime_m277 : Nat.Prime 277 := by norm_num1
private lemma prime_m283 : Nat.Prime 283 := by norm_num1
private lemma prime_m307 : Nat.Prime 307 := by norm_num1
private lemma prime_m331 : Nat.Prime 331 := by norm_num1
private lemma prime_m347 : Nat.Prime 347 := by norm_num1
private lemma prime_m353 : Nat.Prime 353 := by norm_num1
private lemma prime_m383 : Nat.Prime 383 := by norm_num1
private lemma prime_m389 : Nat.Prime 389 := by norm_num1
private lemma prime_m409 : Nat.Prime 409 := by norm_num1
private lemma prime_m439 : Nat.Prime 439 := by norm_num1
private lemma prime_m449 : Nat.Prime 449 := by norm_num1
private lemma prime_m463 : Nat.Prime 463 := by norm_num1
private lemma prime_m479 : Nat.Prime 479 := by norm_num1
private lemma prime_m487 : Nat.Prime 487 := by norm_num1
private lemma prime_m491 : Nat.Prime 491 := by norm_num1
private lemma prime_m523 : Nat.Prime 523 := by norm_num1
private lemma prime_m547 : Nat.Prime 547 := by norm_num1
private lemma prime_m571 : Nat.Prime 571 := by norm_num1
private lemma prime_m577 : Nat.Prime 577 := by norm_num1
private lemma prime_m641 : Nat.Prime 641 := by norm_num1
private lemma prime_m751 : Nat.Prime 751 := by norm_num1
private lemma prime_m769 : Nat.Prime 769 := by norm_num1
private lemma prime_m797 : Nat.Prime 797 := by norm_num1
private lemma prime_m821 : Nat.Prime 821 := by norm_num1
private lemma prime_m857 : Nat.Prime 857 := by norm_num1
private lemma prime_m859 : Nat.Prime 859 := by norm_num1
private lemma prime_m881 : Nat.Prime 881 := by norm_num1
private lemma prime_m929 : Nat.Prime 929 := by norm_num1
private lemma prime_m977 : Nat.Prime 977 := by norm_num1
private lemma prime_m983 : Nat.Prime 983 := by norm_num1
private lemma prime_m1009 : Nat.Prime 1009 := by norm_num1
private lemma prime_m1013 : Nat.Prime 1013 := by norm_num1
private lemma prime_m1091 : Nat.Prime 1091 := by norm_num1
private lemma prime_m1151 : Nat.Prime 1151 := by norm_num1
private lemma prime_m1153 : Nat.Prime 1153 := by norm_num1
private lemma prime_m1163 : Nat.Prime 1163 := by norm_num1
private lemma prime_m1187 : Nat.Prime 1187 := by norm_num1
private lemma prime_m1223 : Nat.Prime 1223 := by norm_num1
private lemma prime_m1229 : Nat.Prime 1229 := by norm_num1
private lemma prime_m1237 : Nat.Prime 1237 := by norm_num1
private lemma prime_m1249 : Nat.Prime 1249 := by norm_num1
private lemma prime_m1289 : Nat.Prime 1289 := by norm_num1
private lemma prime_m1303 : Nat.Prime 1303 := by norm_num1
private lemma prime_m1319 : Nat.Prime 1319 := by norm_num1
private lemma prime_m1427 : Nat.Prime 1427 := by norm_num1
private lemma prime_m1471 : Nat.Prime 1471 := by norm_num1
private lemma prime_m1483 : Nat.Prime 1483 := by norm_num1
private lemma prime_m1511 : Nat.Prime 1511 := by norm_num1
private lemma prime_m1559 : Nat.Prime 1559 := by norm_num1
private lemma prime_m1567 : Nat.Prime 1567 := by norm_num1
private lemma prime_m1579 : Nat.Prime 1579 := by norm_num1
private lemma prime_m1583 : Nat.Prime 1583 := by norm_num1
private lemma prime_m1609 : Nat.Prime 1609 := by norm_num1
private lemma prime_m1621 : Nat.Prime 1621 := by norm_num1
private lemma prime_m1627 : Nat.Prime 1627 := by norm_num1
private lemma prime_m1657 : Nat.Prime 1657 := by norm_num1
private lemma prime_m1667 : Nat.Prime 1667 := by norm_num1
private lemma prime_m1669 : Nat.Prime 1669 := by norm_num1
private lemma prime_m1693 : Nat.Prime 1693 := by norm_num1
private lemma prime_m1721 : Nat.Prime 1721 := by norm_num1
private lemma prime_m1777 : Nat.Prime 1777 := by norm_num1
private lemma prime_m1789 : Nat.Prime 1789 := by norm_num1
private lemma prime_m1831 : Nat.Prime 1831 := by norm_num1
private lemma prime_m1873 : Nat.Prime 1873 := by norm_num1
private lemma prime_m1879 : Nat.Prime 1879 := by norm_num1
private lemma prime_m1907 : Nat.Prime 1907 := by norm_num1
private lemma prime_m1913 : Nat.Prime 1913 := by norm_num1
private lemma prime_m1933 : Nat.Prime 1933 := by norm_num1
private lemma prime_m1951 : Nat.Prime 1951 := by norm_num1
private lemma prime_m1993 : Nat.Prime 1993 := by norm_num1
private lemma prime_m2003 : Nat.Prime 2003 := by norm_num1
private lemma prime_m2063 : Nat.Prime 2063 := by norm_num1
private lemma prime_m2089 : Nat.Prime 2089 := by norm_num1
private lemma prime_m2137 : Nat.Prime 2137 := by norm_num1
private lemma prime_m2207 : Nat.Prime 2207 := by norm_num1
private lemma prime_m2239 : Nat.Prime 2239 := by norm_num1
private lemma prime_m2243 : Nat.Prime 2243 := by norm_num1
private lemma prime_m2281 : Nat.Prime 2281 := by norm_num1
private lemma prime_m2293 : Nat.Prime 2293 := by norm_num1
private lemma prime_m2297 : Nat.Prime 2297 := by norm_num1
private lemma prime_m2309 : Nat.Prime 2309 := by norm_num1
private lemma prime_m2311 : Nat.Prime 2311 := by norm_num1
private lemma prime_m2339 : Nat.Prime 2339 := by norm_num1
private lemma prime_m2347 : Nat.Prime 2347 := by norm_num1
private lemma prime_m2371 : Nat.Prime 2371 := by norm_num1
private lemma prime_m2381 : Nat.Prime 2381 := by norm_num1
private lemma prime_m2393 : Nat.Prime 2393 := by norm_num1
private lemma prime_m2417 : Nat.Prime 2417 := by norm_num1
private lemma prime_m2459 : Nat.Prime 2459 := by norm_num1
private lemma prime_m2467 : Nat.Prime 2467 := by norm_num1
private lemma prime_m2473 : Nat.Prime 2473 := by norm_num1
private lemma prime_m2659 : Nat.Prime 2659 := by norm_num1
private lemma prime_m2683 : Nat.Prime 2683 := by norm_num1
private lemma prime_m2897 : Nat.Prime 2897 := by norm_num1
private lemma prime_m3217 : Nat.Prime 3217 := by norm_num1
private lemma prime_m3299 : Nat.Prime 3299 := by norm_num1
private lemma prime_m3389 : Nat.Prime 3389 := by norm_num1
private lemma prime_m3541 : Nat.Prime 3541 := by norm_num1
private lemma prime_m3739 : Nat.Prime 3739 := by norm_num1
private lemma prime_m3823 : Nat.Prime 3823 := by norm_num1
private lemma prime_m3931 : Nat.Prime 3931 := by norm_num1
private lemma prime_m4129 : Nat.Prime 4129 := by norm_num1
private lemma prime_m4289 : Nat.Prime 4289 := by norm_num1
private lemma prime_m5147 : Nat.Prime 5147 := by norm_num1
private lemma prime_m5153 : Nat.Prime 5153 := by norm_num1
private lemma prime_m5569 : Nat.Prime 5569 := by norm_num1
private lemma prime_m6277 : Nat.Prime 6277 := by norm_num1
private lemma prime_m6473 : Nat.Prime 6473 := by norm_num1
private lemma prime_m6763 : Nat.Prime 6763 := by norm_num1
private lemma prime_m6841 : Nat.Prime 6841 := by norm_num1
private lemma prime_m7297 : Nat.Prime 7297 := by norm_num1
private lemma prime_m7649 : Nat.Prime 7649 := by norm_num1
private lemma prime_m8059 : Nat.Prime 8059 := by norm_num1
private lemma prime_m8669 : Nat.Prime 8669 := by norm_num1
private lemma prime_m8929 : Nat.Prime 8929 := by norm_num1
private lemma prime_m9173 : Nat.Prime 9173 := by norm_num1
private lemma prime_m13681 : Nat.Prime 13681 := by norm_num1
private lemma prime_m14177 : Nat.Prime 14177 := by norm_num1
private lemma prime_m15329 : Nat.Prime 15329 := by norm_num1
private lemma prime_m16097 : Nat.Prime 16097 := by norm_num1
private lemma prime_m16253 : Nat.Prime 16253 := by norm_num1
private lemma prime_m17291 : Nat.Prime 17291 := by norm_num1
private lemma prime_m19777 : Nat.Prime 19777 := by norm_num1
private lemma prime_m22433 : Nat.Prime 22433 := by norm_num1
private lemma prime_m27361 : Nat.Prime 27361 := by norm_num1
private lemma prime_m30113 : Nat.Prime 30113 := by norm_num1
private lemma prime_m30497 : Nat.Prime 30497 := by norm_num1
private lemma prime_m30977 : Nat.Prime 30977 := by norm_num1
private lemma prime_m33889 : Nat.Prime 33889 := by norm_num1
private lemma prime_m34913 : Nat.Prime 34913 := by norm_num1
private lemma prime_m37057 : Nat.Prime 37057 := by norm_num1
private lemma prime_m38113 : Nat.Prime 38113 := by norm_num1
private lemma prime_m38177 : Nat.Prime 38177 := by norm_num1
private lemma prime_m39233 : Nat.Prime 39233 := by norm_num1
private lemma prime_m39769 : Nat.Prime 39769 := by norm_num1
private lemma prime_m40357 : Nat.Prime 40357 := by norm_num1
private lemma prime_m40577 : Nat.Prime 40577 := by norm_num1
private lemma prime_m41057 : Nat.Prime 41057 := by norm_num1
private lemma prime_m41729 : Nat.Prime 41729 := by norm_num1
private lemma prime_m43609 : Nat.Prime 43609 := by norm_num1
private lemma prime_m43627 : Nat.Prime 43627 := by norm_num1
private lemma prime_m43781 : Nat.Prime 43781 := by norm_num1
private lemma prime_m47969 : Nat.Prime 47969 := by norm_num1
private lemma prime_m48353 : Nat.Prime 48353 := by norm_num1
private lemma prime_m49697 : Nat.Prime 49697 := by norm_num1
private lemma prime_m50273 : Nat.Prime 50273 := by norm_num1
private lemma prime_m50849 : Nat.Prime 50849 := by norm_num1
private lemma prime_m55457 : Nat.Prime 55457 := by norm_num1
private lemma prime_m56843 : Nat.Prime 56843 := by norm_num1
private lemma prime_m58049 : Nat.Prime 58049 := by norm_num1
private lemma prime_m58913 : Nat.Prime 58913 := by norm_num1
private lemma prime_m59791 : Nat.Prime 59791 := by norm_num1
private lemma prime_m64609 : Nat.Prime 64609 := by norm_num1
private lemma prime_m67169 : Nat.Prime 67169 := by norm_num1
private lemma prime_m69163 : Nat.Prime 69163 := by norm_num1
private lemma prime_m72673 : Nat.Prime 72673 := by norm_num1
private lemma prime_m75323 : Nat.Prime 75323 := by norm_num1
private lemma prime_m77153 : Nat.Prime 77153 := by norm_num1
private lemma prime_m79393 : Nat.Prime 79393 := by norm_num1
private lemma prime_m79537 : Nat.Prime 79537 := by norm_num1
private lemma prime_m80449 : Nat.Prime 80449 := by norm_num1
private lemma prime_m80513 : Nat.Prime 80513 := by norm_num1
private lemma prime_m80713 : Nat.Prime 80713 := by norm_num1
private lemma prime_m94529 : Nat.Prime 94529 := by norm_num1
private lemma prime_m98543 : Nat.Prime 98543 := by norm_num1
private lemma prime_m98939 : Nat.Prime 98939 := by norm_num1
private lemma prime_m102031 : Nat.Prime 102031 := by
  apply prime_certificate 102031 3 [(2,1,102030),(3,1,70093),(5,1,93794),(19,1,67600),(179,1,9505)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m19
  · exact prime_m179
private lemma prime_m118529 : Nat.Prime 118529 := by
  apply prime_certificate 118529 3 [(2,8,118528),(463,1,1685)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m463
private lemma prime_m122561 : Nat.Prime 122561 := by
  apply prime_certificate 122561 3 [(2,6,122560),(5,1,82331),(383,1,88530)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m383
private lemma prime_m124097 : Nat.Prime 124097 := by
  apply prime_certificate 124097 3 [(2,6,124096),(7,1,75609),(277,1,43596)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m7
  · exact prime_m277
private lemma prime_m129313 : Nat.Prime 129313 := by
  apply prime_certificate 129313 5 [(2,5,129312),(3,2,59253),(449,1,55862)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m449
private lemma prime_m149377 : Nat.Prime 149377 := by
  apply prime_certificate 149377 5 [(2,7,149376),(3,1,91631),(389,1,11898)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m389
private lemma prime_m151969 : Nat.Prime 151969 := by
  apply prime_certificate 151969 7 [(2,5,151968),(3,1,149534),(1583,1,20426)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1583
private lemma prime_m157889 : Nat.Prime 157889 := by
  apply prime_certificate 157889 3 [(2,6,157888),(2467,1,118673)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m2467
private lemma prime_m159073 : Nat.Prime 159073 := by
  apply prime_certificate 159073 7 [(2,5,159072),(3,1,142307),(1657,1,37264)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1657
private lemma prime_m160033 : Nat.Prime 160033 := by
  apply prime_certificate 160033 7 [(2,5,160032),(3,1,51806),(1667,1,74957)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1667
private lemma prime_m162529 : Nat.Prime 162529 := by
  apply prime_certificate 162529 7 [(2,5,162528),(3,1,138818),(1693,1,97535)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1693
private lemma prime_m164449 : Nat.Prime 164449 := by
  apply prime_certificate 164449 7 [(2,5,164448),(3,2,65698),(571,1,89597)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m571
private lemma prime_m166081 : Nat.Prime 166081 := by
  apply prime_certificate 166081 19 [(2,6,166080),(3,1,76103),(5,1,33550),(173,1,56522)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m173
private lemma prime_m185569 : Nat.Prime 185569 := by
  apply prime_certificate 185569 7 [(2,5,185568),(3,1,86212),(1933,1,37420)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1933
private lemma prime_m203617 : Nat.Prime 203617 := by
  apply prime_certificate 203617 13 [(2,5,203616),(3,2,9013),(7,1,111870),(101,1,134247)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m7
  · exact prime_m101
private lemma prime_m211441 : Nat.Prime 211441 := by
  apply prime_certificate 211441 14 [(2,4,211440),(3,1,123107),(5,1,45997),(881,1,210836)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m881
private lemma prime_m211873 : Nat.Prime 211873 := by
  apply prime_certificate 211873 11 [(2,5,211872),(3,1,72181),(2207,1,40614)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2207
private lemma prime_m215329 : Nat.Prime 215329 := by
  apply prime_certificate 215329 17 [(2,5,215328),(3,1,55871),(2243,1,141403)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2243
private lemma prime_m219071 : Nat.Prime 219071 := by
  apply prime_certificate 219071 13 [(2,1,219070),(5,1,93609),(19,1,151007),(1153,1,171228)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m19
  · exact prime_m1153
private lemma prime_m228577 : Nat.Prime 228577 := by
  apply prime_certificate 228577 5 [(2,5,228576),(3,1,147001),(2381,1,31489)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2381
private lemma prime_m261761 : Nat.Prime 261761 := by
  apply prime_certificate 261761 3 [(2,7,261760),(5,1,75083),(409,1,122704)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m409
private lemma prime_m275393 : Nat.Prime 275393 := by
  apply prime_certificate 275393 3 [(2,6,275392),(13,1,48927),(331,1,104442)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m13
  · exact prime_m331
private lemma prime_m290497 : Nat.Prime 290497 := by
  apply prime_certificate 290497 5 [(2,6,290496),(3,1,145961),(17,1,214701),(89,1,16892)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m17
  · exact prime_m89
private lemma prime_m341057 : Nat.Prime 341057 := by
  apply prime_certificate 341057 3 [(2,6,341056),(73,2,326174)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m73
private lemma prime_m358747 : Nat.Prime 358747 := by
  apply prime_certificate 358747 2 [(2,1,358746),(3,1,37876),(59791,1,64)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m59791
private lemma prime_m379649 : Nat.Prime 379649 := by
  apply prime_certificate 379649 3 [(2,8,379648),(1483,1,312019)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m1483
private lemma prime_m383521 : Nat.Prime 383521 := by
  apply prime_certificate 383521 11 [(2,5,383520),(3,1,267000),(5,1,340710),(17,1,320781),(47,1,176314)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m17
  · exact prime_m47
private lemma prime_m389947 : Nat.Prime 389947 := by
  apply prime_certificate 389947 2 [(2,1,389946),(3,1,140569),(17,1,263845),(3823,1,348429)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m17
  · exact prime_m3823
private lemma prime_m414977 : Nat.Prime 414977 := by
  apply prime_certificate 414977 3 [(2,8,414976),(1621,1,392039)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m1621
private lemma prime_m422881 : Nat.Prime 422881 := by
  apply prime_certificate 422881 11 [(2,5,422880),(3,1,274168),(5,1,181133),(881,1,142126)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m881
private lemma prime_m437809 : Nat.Prime 437809 := by
  apply prime_certificate 437809 26 [(2,4,437808),(3,1,155973),(7,1,246156),(1303,1,283713)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m7
  · exact prime_m1303
private lemma prime_m437953 : Nat.Prime 437953 := by
  apply prime_certificate 437953 5 [(2,6,437952),(3,1,59453),(2281,1,189990)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2281
private lemma prime_m451937 : Nat.Prime 451937 := by
  apply prime_certificate 451937 3 [(2,5,451936),(29,1,18785),(487,1,13328)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m29
  · exact prime_m487
private lemma prime_m457153 : Nat.Prime 457153 := by
  apply prime_certificate 457153 5 [(2,6,457152),(3,1,223807),(2381,1,138982)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2381
private lemma prime_m498881 : Nat.Prime 498881 := by
  apply prime_certificate 498881 3 [(2,6,498880),(5,1,7056),(1559,1,142367)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m1559
private lemma prime_m554641 : Nat.Prime 554641 := by
  apply prime_certificate 554641 11 [(2,4,554640),(3,1,301392),(5,1,11179),(2311,1,191720)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m2311
private lemma prime_m590593 : Nat.Prime 590593 := by
  apply prime_certificate 590593 15 [(2,8,590592),(3,1,768),(769,1,472868)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m769
private lemma prime_m591259 : Nat.Prime 591259 := by
  apply prime_certificate 591259 2 [(2,1,591258),(3,1,357423),(98543,1,64)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m98543
private lemma prime_m593633 : Nat.Prime 593633 := by
  apply prime_certificate 593633 3 [(2,5,593632),(13,1,53889),(1427,1,418194)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m13
  · exact prime_m1427
private lemma prime_m600833 : Nat.Prime 600833 := by
  apply prime_certificate 600833 3 [(2,8,600832),(2347,1,370708)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m2347
private lemma prime_m611393 : Nat.Prime 611393 := by
  apply prime_certificate 611393 3 [(2,6,611392),(41,1,609657),(233,1,221397)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m41
  · exact prime_m233
private lemma prime_m644513 : Nat.Prime 644513 := by
  apply prime_certificate 644513 3 [(2,5,644512),(11,1,503304),(1831,1,23110)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m11
  · exact prime_m1831
private lemma prime_m686177 : Nat.Prime 686177 := by
  apply prime_certificate 686177 3 [(2,5,686176),(41,1,661258),(523,1,486381)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m41
  · exact prime_m523
private lemma prime_m702017 : Nat.Prime 702017 := by
  apply prime_certificate 702017 3 [(2,6,702016),(7,1,634237),(1567,1,309638)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m7
  · exact prime_m1567
private lemma prime_m720961 : Nat.Prime 720961 := by
  apply prime_certificate 720961 29 [(2,6,720960),(3,1,685107),(5,1,497404),(751,1,448133)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m751
private lemma prime_m744721 : Nat.Prime 744721 := by
  apply prime_certificate 744721 33 [(2,4,744720),(3,1,631770),(5,1,302156),(29,1,180674),(107,1,397781)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m29
  · exact prime_m107
private lemma prime_m765313 : Nat.Prime 765313 := by
  apply prime_certificate 765313 5 [(2,7,765312),(3,1,682731),(1993,1,450333)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1993
private lemma prime_m782209 : Nat.Prime 782209 := by
  apply prime_certificate 782209 17 [(2,7,782208),(3,2,235594),(7,1,557483),(97,1,232321)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m7
  · exact prime_m97
private lemma prime_m784961 : Nat.Prime 784961 := by
  apply prime_certificate 784961 3 [(2,6,784960),(5,1,734512),(11,1,659986),(223,1,65633)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m11
  · exact prime_m223
private lemma prime_m875617 : Nat.Prime 875617 := by
  apply prime_certificate 875617 5 [(2,5,875616),(3,1,728812),(7,1,313389),(1303,1,381996)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m7
  · exact prime_m1303
private lemma prime_m918913 : Nat.Prime 918913 := by
  apply prime_certificate 918913 5 [(2,7,918912),(3,1,398755),(2393,1,893275)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2393
private lemma prime_m998561 : Nat.Prime 998561 := by
  apply prime_certificate 998561 3 [(2,5,998560),(5,1,272127),(79,2,16415)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m79
private lemma prime_m1025537 : Nat.Prime 1025537 := by
  apply prime_certificate 1025537 3 [(2,9,1025536),(2003,1,600583)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m2003
private lemma prime_m1078849 : Nat.Prime 1078849 := by
  apply prime_certificate 1078849 11 [(2,6,1078848),(3,2,270648),(1873,1,258396)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1873
private lemma prime_m1109281 : Nat.Prime 1109281 := by
  apply prime_certificate 1109281 14 [(2,5,1109280),(3,1,424190),(5,1,510907),(2311,1,343641)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m2311
private lemma prime_m1179649 : Nat.Prime 1179649 := by
  apply prime_certificate 1179649 19 [(2,17,1179648),(3,2,881334)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m3
private lemma prime_m1201217 : Nat.Prime 1201217 := by
  apply prime_certificate 1201217 3 [(2,6,1201216),(137,2,474254)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m137
private lemma prime_m1211489 : Nat.Prime 1211489 := by
  apply prime_certificate 1211489 3 [(2,5,1211488),(17,2,1033378),(131,1,1057824)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m17
  · exact prime_m131
private lemma prime_m1237441 : Nat.Prime 1237441 := by
  apply prime_certificate 1237441 17 [(2,6,1237440),(3,1,278818),(5,1,592144),(1289,1,886570)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m1289
private lemma prime_m1261489 : Nat.Prime 1261489 := by
  apply prime_certificate 1261489 13 [(2,4,1261488),(3,1,1236399),(41,1,481967),(641,1,392307)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m41
  · exact prime_m641
private lemma prime_m1287329 : Nat.Prime 1287329 := by
  apply prime_certificate 1287329 3 [(2,5,1287328),(7,2,753855),(821,1,198810)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m7
  · exact prime_m821
private lemma prime_m1339259 : Nat.Prime 1339259 := by
  apply prime_certificate 1339259 2 [(2,1,1339258),(73,1,158961),(9173,1,953782)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m73
  · exact prime_m9173
private lemma prime_m1346753 : Nat.Prime 1346753 := by
  apply prime_certificate 1346753 3 [(2,6,1346752),(11,1,1008491),(1913,1,562486)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m11
  · exact prime_m1913
private lemma prime_m1452833 : Nat.Prime 1452833 := by
  apply prime_certificate 1452833 3 [(2,5,1452832),(83,1,1156472),(547,1,14825)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m83
  · exact prime_m547
private lemma prime_m1489441 : Nat.Prime 1489441 := by
  apply prime_certificate 1489441 11 [(2,5,1489440),(3,1,444394),(5,1,1412614),(29,1,19079),(107,1,834104)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m29
  · exact prime_m107
private lemma prime_m1495073 : Nat.Prime 1495073 := by
  apply prime_certificate 1495073 3 [(2,5,1495072),(19,1,296473),(2459,1,250790)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m19
  · exact prime_m2459
private lemma prime_m2057537 : Nat.Prime 2057537 := by
  apply prime_certificate 2057537 3 [(2,6,2057536),(13,1,1284859),(2473,1,1094205)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m13
  · exact prime_m2473
private lemma prime_m2152481 : Nat.Prime 2152481 := by
  apply prime_certificate 2152481 3 [(2,5,2152480),(5,1,1889130),(11,1,988425),(1223,1,319992)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m11
  · exact prime_m1223
private lemma prime_m2160833 : Nat.Prime 2160833 := by
  apply prime_certificate 2160833 3 [(2,6,2160832),(19,1,714641),(1777,1,1439256)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m19
  · exact prime_m1777
private lemma prime_m2218561 : Nat.Prime 2218561 := by
  apply prime_certificate 2218561 31 [(2,6,2218560),(3,1,1004955),(5,1,540870),(2311,1,453030)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m2311
private lemma prime_m2256673 : Nat.Prime 2256673 := by
  apply prime_certificate 2256673 5 [(2,5,2256672),(3,1,501924),(11,1,1435960),(2137,1,1561078)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m11
  · exact prime_m2137
private lemma prime_m2265761 : Nat.Prime 2265761 := by
  apply prime_certificate 2265761 3 [(2,5,2265760),(5,1,263960),(7,2,1813111),(17,2,2008886)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m7
  · exact prime_m17
private lemma prime_m2339681 : Nat.Prime 2339681 := by
  apply prime_certificate 2339681 3 [(2,5,2339680),(5,1,970254),(7,1,2017806),(2089,1,433120)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m7
  · exact prime_m2089
private lemma prime_m2440961 : Nat.Prime 2440961 := by
  apply prime_certificate 2440961 3 [(2,8,2440960),(5,1,464999),(1907,1,1900061)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m1907
private lemma prime_m2474881 : Nat.Prime 2474881 := by
  apply prime_certificate 2474881 11 [(2,7,2474880),(3,1,2060681),(5,1,2014499),(1289,1,53130)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m1289
private lemma prime_m2483777 : Nat.Prime 2483777 := by
  apply prime_certificate 2483777 3 [(2,6,2483776),(197,2,436863)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m197
private lemma prime_m2522977 : Nat.Prime 2522977 := by
  apply prime_certificate 2522977 5 [(2,5,2522976),(3,1,1063756),(41,1,202869),(641,1,467970)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m41
  · exact prime_m641
private lemma prime_m2690657 : Nat.Prime 2690657 := by
  apply prime_certificate 2690657 5 [(2,5,2690656),(47,1,2098343),(1789,1,5379)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m47
  · exact prime_m1789
private lemma prime_m2762401 : Nat.Prime 2762401 := by
  apply prime_certificate 2762401 7 [(2,5,2762400),(3,1,1738017),(5,2,2377986),(1151,1,249266)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m1151
private lemma prime_m3016417 : Nat.Prime 3016417 := by
  apply prime_certificate 3016417 5 [(2,5,3016416),(3,1,2515292),(13,1,1602606),(2417,1,732047)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m13
  · exact prime_m2417
private lemma prime_m3060929 : Nat.Prime 3060929 := by
  apply prime_certificate 3060929 3 [(2,6,3060928),(13,2,1319578),(283,1,2158286)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m13
  · exact prime_m283
private lemma prime_m3308801 : Nat.Prime 3308801 := by
  apply prime_certificate 3308801 3 [(2,8,3308800),(5,2,3191796),(11,1,1826425),(47,1,1026814)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m11
  · exact prime_m47
private lemma prime_m3324961 : Nat.Prime 3324961 := by
  apply prime_certificate 3324961 19 [(2,5,3324960),(3,2,2123696),(5,1,640268),(2309,1,822435)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m2309
private lemma prime_m3539521 : Nat.Prime 3539521 := by
  apply prime_certificate 3539521 21 [(2,6,3539520),(3,2,1542740),(5,1,2038114),(1229,1,267299)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m1229
private lemma prime_m3547553 : Nat.Prime 3547553 := by
  apply prime_certificate 3547553 3 [(2,5,3547552),(59,1,1897203),(1879,1,1479336)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m59
  · exact prime_m1879
private lemma prime_m3641857 : Nat.Prime 3641857 := by
  apply prime_certificate 3641857 5 [(2,9,3641856),(3,1,2106353),(2371,1,1675608)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m2371
private lemma prime_m3647393 : Nat.Prime 3647393 := by
  apply prime_certificate 3647393 5 [(2,5,3647392),(7,1,1763097),(19,1,3376460),(857,1,1095299)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m7
  · exact prime_m19
  · exact prime_m857
private lemma prime_m3667553 : Nat.Prime 3667553 := by
  apply prime_certificate 3667553 3 [(2,5,3667552),(7,2,1369457),(2339,1,1953709)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m7
  · exact prime_m2339
private lemma prime_m3792673 : Nat.Prime 3792673 := by
  apply prime_certificate 3792673 5 [(2,5,3792672),(3,2,1902417),(13,1,3564989),(1013,1,1593299)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m13
  · exact prime_m1013
private lemma prime_m4189729 : Nat.Prime 4189729 := by
  apply prime_certificate 4189729 31 [(2,5,4189728),(3,1,779749),(19,1,502280),(2297,1,3136355)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m19
  · exact prime_m2297
private lemma prime_m4227137 : Nat.Prime 4227137 := by
  apply prime_certificate 4227137 3 [(2,6,4227136),(257,2,2345346)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m257
private lemma prime_m6002849 : Nat.Prime 6002849 := by
  apply prime_certificate 6002849 3 [(2,5,6002848),(109,1,3886482),(1721,1,4629495)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m109
  · exact prime_m1721
private lemma prime_m6031937 : Nat.Prime 6031937 := by
  apply prime_certificate 6031937 3 [(2,6,6031936),(307,2,2689278)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m307
private lemma prime_m6237409 : Nat.Prime 6237409 := by
  apply prime_certificate 6237409 7 [(2,5,6237408),(3,1,4467033),(43,1,6150892),(1511,1,3707088)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m43
  · exact prime_m1511
private lemma prime_m6572129 : Nat.Prime 6572129 := by
  apply prime_certificate 6572129 3 [(2,5,6572128),(59,3,6316542)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m59
private lemma prime_m6590081 : Nat.Prime 6590081 := by
  apply prime_certificate 6590081 15 [(2,7,6590080),(5,1,2521099),(7,1,2688922),(1471,1,3567425)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m7
  · exact prime_m1471
private lemma prime_m6925153 : Nat.Prime 6925153 := by
  apply prime_certificate 6925153 5 [(2,5,6925152),(3,1,6262180),(13,1,3588234),(31,1,3255791),(179,1,3888854)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m13
  · exact prime_m31
  · exact prime_m179
private lemma prime_m7591841 : Nat.Prime 7591841 := by
  apply prime_certificate 7591841 3 [(2,5,7591840),(5,1,4643388),(23,1,295760),(2063,1,4931599)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m5
  · exact prime_m23
  · exact prime_m2063
private lemma prime_m7892897 : Nat.Prime 7892897 := by
  apply prime_certificate 7892897 3 [(2,5,7892896),(11,1,6909153),(17,1,6029163),(1319,1,4095875)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m11
  · exact prime_m17
  · exact prime_m1319
private lemma prime_m8035553 : Nat.Prime 8035553 := by
  apply prime_certificate 8035553 3 [(2,5,8035552),(7,1,5375400),(29,1,3274341),(1237,1,5441544)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m7
  · exact prime_m29
  · exact prime_m1237
private lemma prime_m8990209 : Nat.Prime 8990209 := by
  apply prime_certificate 8990209 11 [(2,9,8990208),(3,2,7746558),(1951,1,8445179)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m1951
private lemma prime_m10137857 : Nat.Prime 10137857 := by
  apply prime_certificate 10137857 3 [(2,8,10137856),(199,2,6769816)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m199
private lemma prime_m11453153 : Nat.Prime 11453153 := by
  apply prime_certificate 11453153 3 [(2,5,11453152),(71,3,99491)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact prime_m2
  · exact prime_m71
private lemma prime_m11593409 : Nat.Prime 11593409 := by
  apply prime_certificate 11593409 3 [(2,6,11593408),(79,1,961727),(2293,1,8908079)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m79
  · exact prime_m2293
private lemma prime_m11714401 : Nat.Prime 11714401 := by
  apply prime_certificate 11714401 7 [(2,5,11714400),(3,2,10674681),(5,2,800778),(1627,1,11263868)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact prime_m2
  · exact prime_m3
  · exact prime_m5
  · exact prime_m1627

set_option maxHeartbeats 800000 in
private lemma mixed_0_0 (p : ℕ) (sel : p∈({3,7,11,13,17,19,29,31,37,43}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n97 := root 97 prime_m97 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 97 n97 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n5153 := root 5153 prime_m5153 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n859 := edge 5153 n5153 859 prime_m859 (by decide) (by decide)
    exact clash 257 n257 859 n859 (by decide) 43 prime_m43 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n30977 := root 30977 prime_m30977 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1721 := edge 30977 n30977 1721 prime_m1721 (by decide) (by decide)
    exact clash 41 n41 1721 n1721 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n3060929 := root 3060929 prime_m3060929 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n102031 := edge 3060929 n3060929 102031 prime_m102031 (by decide) (by decide)
    exact clash 41 n41 102031 n102031 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n2265761 := root 2265761 prime_m2265761 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n89 := edge 2265761 n2265761 89 prime_m89 (by decide) (by decide)
    have n383521 := root 383521 prime_m383521 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n113 := edge 383521 n383521 113 prime_m113 (by decide) (by decide)
    have n19 := edge 113 n113 19 prime_m19 (by decide) (by decide)
    exact clash 89 n89 19 n19 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n27361 := root 27361 prime_m27361 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13681 := edge 27361 n27361 13681 prime_m13681 (by decide) (by decide)
    have n6841 := edge 13681 n13681 6841 prime_m6841 (by decide) (by decide)
    exact clash 43 n43 6841 n6841 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n929 := root 929 prime_m929 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n5569 := root 5569 prime_m5569 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 929 n929 5569 n5569 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n8929 := root 8929 prime_m8929 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n19 := edge 8929 n8929 19 prime_m19 (by decide) (by decide)
    exact clash 8929 n8929 19 n19 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n80513 := root 80513 prime_m80513 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 80513 n80513 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n4129 := root 4129 prime_m4129 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 4129 n4129 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_1 (p : ℕ) (sel : p∈({47,59,67,71,73,79,89,97,101,103}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n3308801 := root 3308801 prime_m3308801 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 3308801 n3308801 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨3,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n6572129 := root 6572129 prime_m6572129 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n219071 := edge 6572129 n6572129 219071 prime_m219071 (by decide) (by decide)
    exact clash 41 n41 219071 n219071 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n4289 := root 4289 prime_m4289 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 4289 n4289 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨3,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n11453153 := root 11453153 prime_m11453153 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n2003 := edge 11453153 n11453153 2003 prime_m2003 (by decide) (by decide)
    have n167 := edge 2003 n2003 167 prime_m167 (by decide) (by decide)
    exact clash 41 n41 167 n167 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n341057 := root 341057 prime_m341057 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n56843 := edge 341057 n341057 56843 prime_m56843 (by decide) (by decide)
    have n1579 := edge 56843 n56843 1579 prime_m1579 (by decide) (by decide)
    have n79 := edge 1579 n1579 79 prime_m79 (by decide) (by decide)
    exact clash 1579 n1579 79 n79 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n998561 := root 998561 prime_m998561 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n3541 := edge 998561 n998561 3541 prime_m3541 (by decide) (by decide)
    exact clash 41 n41 3541 n3541 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n290497 := root 290497 prime_m290497 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 290497 n290497 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n782209 := root 782209 prime_m782209 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 782209 n782209 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n203617 := root 203617 prime_m203617 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1669 := edge 203617 n203617 1669 prime_m1669 (by decide) (by decide)
    have n167 := edge 1669 n1669 167 prime_m167 (by decide) (by decide)
    exact clash 41 n41 167 n167 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n19777 := root 19777 prime_m19777 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 19777 n19777 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_2 (p : ℕ) (sel : p∈({107,131,137,163,173,179,193,197,199,211}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n1489441 := root 1489441 prime_m1489441 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n744721 := edge 1489441 n1489441 744721 prime_m744721 (by decide) (by decide)
    exact clash 43 n43 744721 n744721 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n1211489 := root 1211489 prime_m1211489 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 1211489 n1211489 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n1201217 := root 1201217 prime_m1201217 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n1201217 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n41729 := root 41729 prime_m41729 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 41729 n41729 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n166081 := root 166081 prime_m166081 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 166081 n166081 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n6925153 := root 6925153 prime_m6925153 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n577 := edge 6925153 n6925153 577 prime_m577 (by decide) (by decide)
    exact clash 6925153 n6925153 577 n577 (by decide) 17 prime_m17 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n37057 := root 37057 prime_m37057 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 37057 n37057 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n2483777 := root 2483777 prime_m2483777 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 2483777 n2483777 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n10137857 := root 10137857 prime_m10137857 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n97 := edge 10137857 n10137857 97 prime_m97 (by decide) (by decide)
    exact clash 41 n41 97 n97 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n94529 := root 94529 prime_m94529 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n137 := edge 94529 n94529 137 prime_m137 (by decide) (by decide)
    exact clash 94529 n94529 137 n137 (by decide) 23 prime_m23 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_3 (p : ℕ) (sel : p∈({223,227,233,239,257,263,277,307,317,331}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n784961 := root 784961 prime_m784961 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43609 := edge 784961 n784961 43609 prime_m43609 (by decide) (by decide)
    exact clash 41 n41 43609 n43609 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n50849 := root 50849 prime_m50849 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 50849 n50849 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n611393 := root 611393 prime_m611393 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 611393 n611393 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n7649 := root 7649 prime_m7649 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 7649 n7649 5 prime_m5 (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n4227137 := root 4227137 prime_m4227137 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n3217 := edge 4227137 n4227137 3217 prime_m3217 (by decide) (by decide)
    have n1609 := edge 3217 n3217 1609 prime_m1609 (by decide) (by decide)
    exact clash 41 n41 1609 n1609 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n58913 := root 58913 prime_m58913 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1091 := edge 58913 n58913 1091 prime_m1091 (by decide) (by decide)
    exact clash 41 n41 1091 n1091 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n124097 := root 124097 prime_m124097 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 257 n257 124097 n124097 (by decide) 43 prime_m43 (by decide) (by decide) (by decide)
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n6031937 := root 6031937 prime_m6031937 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 6031937 n6031937 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n40577 := root 40577 prime_m40577 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n6763 := edge 40577 n40577 6763 prime_m6763 (by decide) (by decide)
    have n19 := edge 6763 n6763 19 prime_m19 (by decide) (by decide)
    have n89 := edge 6763 n6763 89 prime_m89 (by decide) (by decide)
    exact clash 19 n19 89 n89 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n275393 := root 275393 prime_m275393 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 275393 n275393 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_4 (p : ℕ) (sel : p∈({353,383,389,397,409,419,443,449,463,479}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n33889 := root 33889 prime_m33889 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n3389 := edge 33889 n33889 3389 prime_m3389 (by decide) (by decide)
    exact clash 33889 n33889 3389 n3389 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n122561 := root 122561 prime_m122561 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 122561 n122561 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n149377 := root 149377 prime_m149377 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n3931 := edge 149377 n149377 3931 prime_m3931 (by decide) (by decide)
    have n983 := edge 3931 n3931 983 prime_m983 (by decide) (by decide)
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n983 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n38113 := root 38113 prime_m38113 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n19 := edge 38113 n38113 19 prime_m19 (by decide) (by decide)
    have n59 := edge 38113 n38113 59 prime_m59 (by decide) (by decide)
    exact clash 19 n19 59 n59 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n261761 := root 261761 prime_m261761 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43627 := edge 261761 n261761 43627 prime_m43627 (by decide) (by decide)
    have n13 := edge 43627 n43627 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n80449 := root 80449 prime_m80449 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 80449 n80449 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n14177 := root 14177 prime_m14177 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n139 := edge 14177 n14177 139 prime_m139 (by decide) (by decide)
    exact clash 41 n41 139 n139 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n129313 := root 129313 prime_m129313 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n129313 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n118529 := root 118529 prime_m118529 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n439 := edge 118529 n118529 439 prime_m439 (by decide) (by decide)
    exact clash 118529 n118529 439 n439 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n15329 := root 15329 prime_m15329 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 15329 n15329 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_5 (p : ℕ) (sel : p∈({487,503,523,547,571,613,641,673,701,751}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n451937 := root 451937 prime_m451937 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n75323 := edge 451937 n451937 75323 prime_m75323 (by decide) (by decide)
    have n6277 := edge 75323 n75323 6277 prime_m6277 (by decide) (by decide)
    exact clash 257 n257 6277 n6277 (by decide) 43 prime_m43 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n16097 := root 16097 prime_m16097 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n2683 := edge 16097 n16097 2683 prime_m2683 (by decide) (by decide)
    exact clash 43 n43 2683 n2683 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n686177 := root 686177 prime_m686177 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n97 := edge 686177 n686177 97 prime_m97 (by decide) (by decide)
    exact clash 41 n41 97 n97 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n1452833 := root 1452833 prime_m1452833 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n80713 := edge 1452833 n1452833 80713 prime_m80713 (by decide) (by decide)
    have n40357 := edge 80713 n80713 40357 prime_m40357 (by decide) (by decide)
    have n1187 := edge 40357 n40357 1187 prime_m1187 (by decide) (by decide)
    exact clash 43 n43 1187 n1187 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n164449 := root 164449 prime_m164449 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 164449 n164449 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n39233 := root 39233 prime_m39233 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 39233 n39233 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n2522977 := root 2522977 prime_m2522977 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1261489 := edge 2522977 n2522977 1261489 prime_m1261489 (by decide) (by decide)
    have n1249 := edge 1261489 n1261489 1249 prime_m1249 (by decide) (by decide)
    exact clash 1261489 n1261489 1249 n1249 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n64609 := root 64609 prime_m64609 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 64609 n64609 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n22433 := root 22433 prime_m22433 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n3739 := edge 22433 n22433 3739 prime_m3739 (by decide) (by decide)
    exact clash 43 n43 3739 n3739 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n720961 := root 720961 prime_m720961 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 720961 n720961 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_6 (p : ℕ) (sel : p∈({757,769,821,827,857,881,907,941,953,1013}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n72673 := root 72673 prime_m72673 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 72673 n72673 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n590593 := root 590593 prime_m590593 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n37 := edge 590593 n590593 37 prime_m37 (by decide) (by decide)
    have n19 := edge 37 n37 19 prime_m19 (by decide) (by decide)
    have n347 := edge 590593 n590593 347 prime_m347 (by decide) (by decide)
    have n29 := edge 347 n347 29 prime_m29 (by decide) (by decide)
    exact clash 19 n19 29 n29 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n1287329 := root 1287329 prime_m1287329 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 1287329 n1287329 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n79393 := root 79393 prime_m79393 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 79393 n79393 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n3647393 := root 3647393 prime_m3647393 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n97 := edge 3647393 n3647393 97 prime_m97 (by decide) (by decide)
    exact clash 41 n41 97 n97 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n422881 := root 422881 prime_m422881 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n211441 := edge 422881 n422881 211441 prime_m211441 (by decide) (by decide)
    exact clash 41 n41 211441 n211441 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n58049 := root 58049 prime_m58049 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 58049 n58049 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n30113 := root 30113 prime_m30113 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 30113 n30113 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n30497 := root 30497 prime_m30497 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 30497 n30497 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n3792673 := root 3792673 prime_m3792673 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n181 := edge 3792673 n3792673 181 prime_m181 (by decide) (by decide)
    exact clash 41 n41 181 n181 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_7 (p : ℕ) (sel : p∈({1091,1151,1193,1223,1229,1237,1283,1289,1303,1319}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n34913 := root 34913 prime_m34913 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 34913 n34913 23 prime_m23 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2762401 := root 2762401 prime_m2762401 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n797 := edge 2762401 n2762401 797 prime_m797 (by decide) (by decide)
    exact clash 41 n41 797 n797 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n38177 := root 38177 prime_m38177 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 38177 n38177 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2152481 := root 2152481 prime_m2152481 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n358747 := edge 2152481 n2152481 358747 prime_m358747 (by decide) (by decide)
    have n13 := edge 358747 n358747 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n3539521 := root 3539521 prime_m3539521 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 3539521 n3539521 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n8035553 := root 8035553 prime_m8035553 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1339259 := edge 8035553 n8035553 1339259 prime_m1339259 (by decide) (by decide)
    have n13 := edge 1339259 n1339259 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n41057 := root 41057 prime_m41057 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n2281 := edge 41057 n41057 2281 prime_m2281 (by decide) (by decide)
    exact clash 41 n41 2281 n2281 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2474881 := root 2474881 prime_m2474881 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1237441 := edge 2474881 n2474881 1237441 prime_m1237441 (by decide) (by decide)
    have n103 := edge 1237441 n1237441 103 prime_m103 (by decide) (by decide)
    have n13 := edge 103 n103 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n875617 := root 875617 prime_m875617 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n437809 := edge 875617 n875617 437809 prime_m437809 (by decide) (by decide)
    have n43781 := edge 437809 n437809 43781 prime_m43781 (by decide) (by decide)
    have n7297 := edge 43781 n43781 7297 prime_m7297 (by decide) (by decide)
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n7297 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n7892897 := root 7892897 prime_m7892897 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 7892897 n7892897 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_8 (p : ℕ) (sel : p∈({1427,1471,1483,1499,1511,1553,1559,1567,1571,1583}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n593633 := root 593633 prime_m593633 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n98939 := edge 593633 n593633 98939 prime_m98939 (by decide) (by decide)
    have n97 := edge 98939 n98939 97 prime_m97 (by decide) (by decide)
    exact clash 41 n41 97 n97 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n6590081 := root 6590081 prime_m6590081 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n479 := edge 6590081 n6590081 479 prime_m479 (by decide) (by decide)
    have n2293 := edge 6590081 n6590081 2293 prime_m2293 (by decide) (by decide)
    have n37 := edge 2293 n2293 37 prime_m37 (by decide) (by decide)
    have n19 := edge 37 n37 19 prime_m19 (by decide) (by decide)
    exact clash 479 n479 19 n19 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n379649 := root 379649 prime_m379649 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 379649 n379649 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n47969 := root 47969 prime_m47969 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n47969 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n6237409 := root 6237409 prime_m6237409 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n48353 := root 48353 prime_m48353 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n8059 := edge 48353 n48353 8059 prime_m8059 (by decide) (by decide)
    exact clash 6237409 n6237409 8059 n8059 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n49697 := root 49697 prime_m49697 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 49697 n49697 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n498881 := root 498881 prime_m498881 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n67 := edge 498881 n498881 67 prime_m67 (by decide) (by decide)
    exact clash 498881 n498881 67 n67 (by decide) 17 prime_m17 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n702017 := root 702017 prime_m702017 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 257 n257 702017 n702017 (by decide) 43 prime_m43 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n50273 := root 50273 prime_m50273 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 50273 n50273 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n151969 := root 151969 prime_m151969 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 151969 n151969 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_9 (p : ℕ) (sel : p∈({1621,1627,1657,1667,1693,1721,1733,1777,1789,1831}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n414977 := root 414977 prime_m414977 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n69163 := edge 414977 n414977 69163 prime_m69163 (by decide) (by decide)
    have n17291 := edge 69163 n69163 17291 prime_m17291 (by decide) (by decide)
    exact clash 43 n43 17291 n17291 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n11714401 := root 11714401 prime_m11714401 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 11714401 n11714401 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n159073 := root 159073 prime_m159073 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n79537 := edge 159073 n159073 79537 prime_m79537 (by decide) (by decide)
    have n39769 := edge 79537 n79537 39769 prime_m39769 (by decide) (by decide)
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n39769 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n160033 := root 160033 prime_m160033 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 160033 n160033 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n162529 := root 162529 prime_m162529 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n16253 := edge 162529 n162529 16253 prime_m16253 (by decide) (by decide)
    exact clash 41 n41 16253 n16253 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n6002849 := root 6002849 prime_m6002849 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 6002849 n6002849 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n55457 := root 55457 prime_m55457 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 55457 n55457 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n2160833 := root 2160833 prime_m2160833 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 2160833 n2160833 13 prime_m13 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n2690657 := root 2690657 prime_m2690657 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n977 := edge 2690657 n2690657 977 prime_m977 (by decide) (by decide)
    have n163 := edge 977 n977 163 prime_m163 (by decide) (by decide)
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n163 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n644513 := root 644513 prime_m644513 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 644513 n644513 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_10 (p : ℕ) (sel : p∈({1873,1879,1907,1913,1933,1951,1993,2003,2063,2089}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n1078849 := root 1078849 prime_m1078849 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 1078849 n1078849 5 prime_m5 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n3547553 := root 3547553 prime_m3547553 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n591259 := edge 3547553 n3547553 591259 prime_m591259 (by decide) (by decide)
    have n37 := edge 591259 n591259 37 prime_m37 (by decide) (by decide)
    have n19 := edge 37 n37 19 prime_m19 (by decide) (by decide)
    exact clash 591259 n591259 19 n19 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2440961 := root 2440961 prime_m2440961 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n2659 := edge 2440961 n2440961 2659 prime_m2659 (by decide) (by decide)
    exact clash 41 n41 2659 n2659 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n1346753 := root 1346753 prime_m1346753 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n193 := edge 1346753 n1346753 193 prime_m193 (by decide) (by decide)
    have n1163 := edge 1346753 n1346753 1163 prime_m1163 (by decide) (by decide)
    exact clash 193 n193 1163 n1163 (by decide) 97 prime_m97 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n185569 := root 185569 prime_m185569 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 185569 n185569 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n8990209 := root 8990209 prime_m8990209 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n491 := edge 8990209 n8990209 491 prime_m491 (by decide) (by decide)
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n491 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n765313 := root 765313 prime_m765313 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 257 n257 765313 n765313 (by decide) 43 prime_m43 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n1025537 := root 1025537 prime_m1025537 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n2897 := edge 1025537 n1025537 2897 prime_m2897 (by decide) (by decide)
    exact clash 41 n41 2897 n2897 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n7591841 := root 7591841 prime_m7591841 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n491 := edge 7591841 n7591841 491 prime_m491 (by decide) (by decide)
    exact root_meets_edge ps dv prime_m41 (by decide) (by decide +kernel) n491 (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2339681 := root 2339681 prime_m2339681 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n389947 := edge 2339681 n2339681 389947 prime_m389947 (by decide) (by decide)
    have n13 := edge 389947 n389947 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_11 (p : ℕ) (sel : p∈({2099,2137,2207,2243,2281,2293,2297,2309,2311,2339}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n67169 := root 67169 prime_m67169 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n2239 := edge 67169 n67169 2239 prime_m2239 (by decide) (by decide)
    exact clash 67169 n67169 2239 n2239 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2256673 := root 2256673 prime_m2256673 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 2256673 n2256673 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n211873 := root 211873 prime_m211873 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 211873 n211873 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n215329 := root 215329 prime_m215329 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n353 := edge 215329 n215329 353 prime_m353 (by decide) (by decide)
    have n59 := edge 353 n353 59 prime_m59 (by decide) (by decide)
    exact clash 215329 n215329 59 n59 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n437953 := root 437953 prime_m437953 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 437953 n437953 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n11593409 := root 11593409 prime_m11593409 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1009 := edge 11593409 n11593409 1009 prime_m1009 (by decide) (by decide)
    exact clash 11593409 n11593409 1009 n1009 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n4189729 := root 4189729 prime_m4189729 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n3299 := edge 4189729 n4189729 3299 prime_m3299 (by decide) (by decide)
    exact clash 4189729 n4189729 3299 n3299 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n3324961 := root 3324961 prime_m3324961 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n5147 := edge 3324961 n3324961 5147 prime_m5147 (by decide) (by decide)
    exact clash 43 n43 5147 n5147 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    have n2218561 := root 2218561 prime_m2218561 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n1109281 := edge 2218561 n2218561 1109281 prime_m1109281 (by decide) (by decide)
    have n554641 := edge 1109281 n1109281 554641 prime_m554641 (by decide) (by decide)
    exact clash 43 n43 554641 n554641 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n3667553 := root 3667553 prime_m3667553 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n257 := root 257 prime_m257 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n43 := edge 257 n257 43 prime_m43 (by decide) (by decide)
    exact clash 3667553 n3667553 43 n43 (by decide) 11 prime_m11 (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_0_12 (p : ℕ) (sel : p∈({2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n600833 := root 600833 prime_m600833 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n13 := edge 600833 n600833 13 prime_m13 (by decide) (by decide)
    exact clash 41 n41 13 n13 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n3641857 := root 3641857 prime_m3641857 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 3641857 n3641857 11 prime_m11 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n457153 := root 457153 prime_m457153 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n228577 := edge 457153 n457153 228577 prime_m228577 (by decide) (by decide)
    exact clash 41 n41 228577 n228577 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n918913 := root 918913 prime_m918913 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n8669 := edge 918913 n918913 8669 prime_m8669 (by decide) (by decide)
    exact sq 8669 n8669 17 prime_m17 (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n77153 := root 77153 prime_m77153 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 77153 n77153 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n3016417 := root 3016417 prime_m3016417 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n233 := edge 3016417 n3016417 233 prime_m233 (by decide) (by decide)
    have n6473 := edge 3016417 n3016417 6473 prime_m6473 (by decide) (by decide)
    exact clash 233 n233 6473 n6473 (by decide) 13 prime_m13 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n1495073 := root 1495073 prime_m1495073 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 1495073 n1495073 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n157889 := root 157889 prime_m157889 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    have n19 := edge 157889 n157889 19 prime_m19 (by decide) (by decide)
    exact clash 157889 n157889 19 n19 (by decide) 5 prime_m5 (by decide) (by decide) (by decide)
  · refine ⟨1,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n41 := root 41 prime_m41 (by decide) (Or.inr (by decide +kernel))
    have n2057537 := root 2057537 prime_m2057537 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact clash 41 n41 2057537 n2057537 (by decide) 7 prime_m7 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
lemma mixed_at_0 (p : ℕ) (sel : p∈({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^0*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_0 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_1 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_2 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_3 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_4 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_5 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_6 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_7 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_8 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_9 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_10 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_11 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)
  · exact mixed_0_12 _ (by decide)

set_option maxHeartbeats 800000 in
private lemma mixed_11_0 (p : ℕ) (sel : p∈({3}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^11*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_singleton] at sel
  rcases sel with rfl
  · refine ⟨2,by decide,?_⟩
    intro S ps k dv
    obtain ⟨root,edge,sq,clash⟩ := node_rules ps dv
    have n1179649 := root 1179649 prime_m1179649 (by decide) (Or.inl (mixed_factor (by decide +kernel) (by decide)))
    exact sq 1179649 n1179649 5 prime_m5 (by decide) (by decide)

set_option maxRecDepth 4096 in
lemma mixed_at_11 (p : ℕ) (sel : p∈({3}:Finset ℕ)) :
  ∃ j : ℕ,0<j ∧ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
    ¬ ((2^(8*2^11*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  simp only [Finset.mem_singleton] at sel
  rcases sel with rfl
  · exact mixed_11_0 _ (by decide)

end FermatSeeds

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

/-- The primitive quotients are eventually prime. -/
def H1 : Prop :=
  ∀ t p : ℕ, p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∃ K, ∀ j≥K,(Q j).Prime) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

/-- Arbitrarily late composite quotients each force two distinct Mersenne primes. -/
def H2 : Prop :=
  ∀ t p : ℕ, p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∀ K, ∃ j≥K, ¬(Q j).Prime ∧ ∃ r∈C (Q j), ∃ s∈C (Q j), r≠s ∧
    (∃ e : ℕ,e.Prime ∧ r+1=2^e) ∧ ∃ e : ℕ,e.Prime ∧ s+1=2^e) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

lemma strict_edge {q r : ℕ} (hq : q.Prime) (q3 : 3<q) (hr : r.Prime) (r3 : 3<r)
    (dv : r∣q+1) : r<q := by
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  obtain ⟨b,e⟩ := dv
  have hb : 2≤b := by
    by_contra! small
    have h : b=0 ∨ b=1 := by omega
    rcases h with h|h
    · simp [h] at e
    · simp [h] at e
      obtain ⟨i,hi⟩ := qo
      obtain ⟨j,hj⟩ := ro
      omega
  nlinarith

/-- The least set containing the ordinary factors of a seed and closed under successors. -/
lemma least_support (D : ℕ) (hD : 0<D) :
    ∃ C : Finset ℕ, (∀ q∈C, q.Prime ∧ 3<q ∧ q≤D) ∧
      (∀ r∈D.primeFactors, 3<r → r∈C) ∧
      (∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C) ∧
      ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
        (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S := by
  classical
  let U := (Finset.Icc 4 D).filter Nat.Prime
  let C := U.filter fun r => ∀ S : Finset ℕ, (∀ p∈D.primeFactors, 3<p → p∈S) →
    (∀ q∈S, ∀ p∈(q+1).primeFactors, 3<p → p∈S) → r∈S
  refine ⟨C,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨hu,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hu
    exact ⟨hp,(Finset.mem_Icc.mp hb).1,(Finset.mem_Icc.mp hb).2⟩
  · intro r hr h3
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨h3,Nat.le_of_dvd hD (Nat.dvd_of_mem_primeFactors hr)⟩,Nat.prime_of_mem_primeFactors hr⟩,
      fun S root _ => root r hr h3⟩
  · intro q hq r hr h3
    obtain ⟨hu,H⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hu
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨h3,(strict_edge hp l (Nat.prime_of_mem_primeFactors hr) h3 (Nat.dvd_of_mem_primeFactors hr)).le.trans u⟩,Nat.prime_of_mem_primeFactors hr⟩,
      fun S root edge => edge q (H S root edge) r hr h3⟩
  · intro S root edge r hr
    exact (Finset.mem_filter.mp hr).2 S root edge

lemma right_depth (S : Finset ℕ) (hS : ∀ r∈S, r.Prime ∧ 3<r) (k b p : ℕ) :
    (2^k*3^b*∏ r∈S,r).factorization p =
      (if p=2 then k else 0)+(if p=3 then b else 0)+(if p∈S then 1 else 0) := by
  classical
  have nz : ∀ r∈S, r≠0 := fun r hr => (hS r hr).1.ne_zero
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nz,Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  have sum : (∑ r∈S,r.factorization p) = if p∈S then 1 else 0 := by
    calc _ = ∑ r∈S, (if r=p then 1 else 0) := Finset.sum_congr rfl (fun r hr => by
           rw [(hS r hr).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp
  simp [sum,Finsupp.single_apply,eq_comm]

lemma sources_in_support {D : ℕ} {C : Finset ℕ}
    (root : ∀ p∈D.primeFactors, 3<p → p∈C)
    (edge : ∀ q∈C, ∀ p∈(q+1).primeFactors, 3<p → p∈C)
    (hD : D≠0) {p : ℕ} (hp : p.Prime) (p3 : 3<p)
    (hd : p∣D*∏q∈C,(q+1)) : p∈C := by
  rcases hp.dvd_mul.mp hd with a|a
  · exact root p (Nat.mem_primeFactors.mpr ⟨hp,a,hD⟩) p3
  · obtain ⟨q,hq,div⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp a
    exact edge q hq p (Nat.mem_primeFactors.mpr ⟨hp,div,by omega⟩) p3

lemma support_from_completion {D k b : ℕ} {S : Finset ℕ}
    (hS : ∀ q∈S, q.Prime ∧ 3<q)
    (hd : D*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏ q∈S,q) :
    (∀ p∈D.primeFactors, 3<p → p∈S) ∧ (∀ q∈S, ∀ p∈(q+1).primeFactors, 3<p → p∈S) := by
  have forced {p : ℕ} (hp : p.Prime) (p3 : 3<p) (h : p∣D*∏q∈S,(q+1)) : p∈S := by
    have cop := (((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right b)
    obtain ⟨q,hq,e⟩ := (hp.prime.dvd_finsetProd_iff id).mp (cop.dvd_of_dvd_mul_left (h.trans hd))
    exact ((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp e) ▸ hq
  exact ⟨fun p hp h => forced (Nat.prime_of_mem_primeFactors hp) h ((Nat.dvd_of_mem_primeFactors hp).mul_right _),
    fun q hq p hp h => forced (Nat.prime_of_mem_primeFactors hp) h
      (((Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)⟩


lemma least_ledger {D b : ℕ} (hD : 0<D) {C : Finset ℕ}
    (pr : ∀ r∈C, r.Prime ∧ 3<r)
    (root : ∀ p∈D.primeFactors, 3<p → p∈C)
    (edge : ∀ q∈C, ∀ p∈(q+1).primeFactors, 3<p → p∈C)
    (least : ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S) :
    let A := D * ∏ q∈C,(q+1)
    (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
      D*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏ q∈S,q) ↔
    A.factorization 3≤b ∧ ∀ r∈C,A.factorization r≤1 := by
  classical
  let A := D * ∏ q∈C,(q+1)
  have nA : A≠0 := mul_ne_zero hD.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have nR (S : Finset ℕ) (prS : ∀ q∈S,q.Prime ∧ 3<q) (k : ℕ) :
      2^k*3^b*∏ q∈S,q≠0 := mul_ne_zero (by positivity)
        (Finset.prod_ne_zero_iff.mpr (fun q hq => (prS q hq).1.ne_zero))
  constructor
  · rintro ⟨S,hS,k,hd⟩
    obtain ⟨rootS,edgeS⟩ := support_from_completion hS hd
    have sub := least S rootS edgeS
    have divides : A∣2^k*3^b*∏q∈S,q :=
      (Nat.mul_dvd_mul_left D (Finset.prod_dvd_prod_of_subset C S (fun q => q+1) sub)).trans hd
    have vals := (Nat.factorization_le_iff_dvd nA (nR S hS k)).mpr divides
    have three : 3∉S := fun h => (lt_irrefl _ ((hS 3 h).2))
    constructor
    · have v := vals 3
      rw [right_depth S hS] at v
      simpa [three] using v
    · intro r hr
      have v := vals r
      have h3 := (pr r hr).2
      rw [right_depth S hS] at v
      simpa [show r≠2 by omega,show r≠3 by omega,sub hr] using v
  · rintro ⟨three,single⟩
    change A.factorization 3≤b at three
    refine ⟨C,pr,A.factorization 2,(Nat.factorization_le_iff_dvd nA (nR C pr _)).mp ?_⟩
    intro p
    rw [right_depth C pr]
    by_cases p2 : p=2
    · subst p; simp
    by_cases p3 : p=3
    · subst p; simp; omega
    by_cases mem : p∈C
    · simpa [p2,p3,mem] using single p mem
    have zero : A.factorization p=0 := by
      by_contra! pos
      have pp := Nat.prime_of_mem_primeFactors ((show p∈A.primeFactors from Finsupp.mem_support_iff.mpr pos))
      have hd := Nat.dvd_of_factorization_pos pos
      have ge := pp.two_le
      exact mem (sources_in_support root edge hD.ne' pp (by omega) hd)
    simp [p2,p3,mem,zero]



lemma valuation_mem {D : ℕ} {C : Finset ℕ}
    (least : ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S)
    (root : ∀ r∈D.primeFactors, 3<r → r∈C)
    (edge : ∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C)
    {r : ℕ} (hr : r∈C) : r∣D*∏q∈C,(q+1) := by
  classical
  by_contra no
  have bad := least (C.erase r) (by
    intro p hp h3
    refine Finset.mem_erase.mpr ⟨?_,root p hp h3⟩
    rintro rfl
    exact no ((Nat.dvd_of_mem_primeFactors hp).mul_right _)) (by
    intro q hq p hp h3
    have qC := Finset.mem_of_mem_erase hq
    refine Finset.mem_erase.mpr ⟨?_,edge q qC p hp h3⟩
    rintro rfl
    exact no (((Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem (fun z => z+1) qC)).mul_left _))
  exact Finset.notMem_erase r C (bad hr)

lemma separate_sources {A B : ℕ} {X Y : Finset ℕ}
    (prX : ∀ p∈X,p.Prime ∧ 3<p)
    (seedX : ∀ p∈X,p∣A*∏q∈X,(q+1)) (seedY : ∀ p∈Y,p∣B*∏q∈Y,(q+1))
    (cap : ∀ r∈X∪Y, ¬ r^2∣(A*B)*∏q∈X∪Y,(q+1)) : Disjoint X Y := by
  classical
  by_contra non
  have ne : (X∩Y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp non
  let r := (X∩Y).max' ne
  have hr : r∈X∩Y := Finset.max'_mem _ ne
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hr
  obtain ⟨rp,r3⟩ := prX r hx
  have cop : r.Coprime (∏q∈X∩Y,(q+1)) := rp.coprime_iff_not_dvd.mpr (by
    intro d
    obtain ⟨q,hq,qd⟩ := (rp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp d
    obtain ⟨qp,q3⟩ := prX q (Finset.mem_inter.mp hq).1
    exact (not_lt_of_ge (Finset.le_max' _ q hq)) (strict_edge qp q3 rp r3 qd))
  have eq : (A*(∏q∈X,(q+1)))*(B*(∏q∈Y,(q+1))) =
      ((A*B)*(∏q∈X∪Y,(q+1)))*(∏q∈X∩Y,(q+1)) := by
    have h := Finset.prod_union_inter (s₁:=X) (s₂:=Y) (f:=fun q : ℕ => q+1)
    calc _ = (A*B)*((∏q∈X,(q+1))*(∏q∈Y,(q+1))) := by ring
         _ = _ := by rw [←h]; ring
  have hd := mul_dvd_mul (seedX r hx) (seedY r hy)
  rw [eq,←pow_two] at hd
  exact cap r (Finset.mem_union_left _ hx) ((cop.pow_left 2).dvd_of_dvd_mul_right hd)


lemma split_ledger {A B b : ℕ} (a0 : 0<A) (b0 : 0<B) {X Y : Finset ℕ}
    (prX : ∀ p∈X,p.Prime ∧ 3<p) (prY : ∀ p∈Y,p.Prime ∧ 3<p)
    (rootX : ∀ p∈A.primeFactors, 3<p → p∈X) (rootY : ∀ p∈B.primeFactors, 3<p → p∈Y)
    (edgeX : ∀ q∈X, ∀ p∈(q+1).primeFactors, 3<p → p∈X)
    (edgeY : ∀ q∈Y, ∀ p∈(q+1).primeFactors, 3<p → p∈Y)
    (leastX : ∀ S : Finset ℕ, (∀ r∈A.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → X⊆S)
    (leastY : ∀ S : Finset ℕ, (∀ r∈B.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → Y⊆S) :
    let U := A*∏q∈X,(q+1)
    let V := B*∏q∈Y,(q+1)
    (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
      (A*B)*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏q∈S,q) ↔
    Disjoint X Y ∧ U.factorization 3+V.factorization 3≤b ∧
      (∀ r∈X,U.factorization r≤1) ∧ (∀ r∈Y,V.factorization r≤1) := by
  classical
  let U := A*∏q∈X,(q+1)
  let V := B*∏q∈Y,(q+1)
  let W := (A*B)*∏q∈X∪Y,(q+1)
  have nz (i : ℕ) (hi : 0 < i) (S : Finset ℕ) : i*∏q∈S,(q+1)≠0 :=
    mul_ne_zero hi.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have hr {p : ℕ} : p∈(A*B).primeFactors ↔ p∈A.primeFactors ∨ p∈B.primeFactors := by
    rw [Nat.primeFactors_mul a0.ne' b0.ne',Finset.mem_union]
  have whole := least_ledger (b:=b) (C:=X∪Y) (Nat.mul_pos a0 b0)
    (fun p hp => (Finset.mem_union.mp hp).elim (prX p) (prY p)) (fun r h h3 =>
      (hr.mp h).elim (fun e => Finset.mem_union_left _ (rootX r e h3))
        (fun e => Finset.mem_union_right _ (rootY r e h3))) (fun q hq r h h3 =>
      (Finset.mem_union.mp hq).elim (fun e => Finset.mem_union_left _ (edgeX q e r h h3))
        (fun e => Finset.mem_union_right _ (edgeY q e r h h3))) (fun S root edge =>
      Finset.union_subset (leastX S (fun r h => root r (hr.mpr (Or.inl h))) edge)
        (leastY S (fun r h => root r (hr.mpr (Or.inr h))) edge))
  have sum (sep : Disjoint X Y) (p : ℕ) : W.factorization p=U.factorization p+V.factorization p := by
    have eq : W = U*V := by dsimp [W,U,V]; rw [Finset.prod_union sep]; ring
    rw [eq,Nat.factorization_mul (nz A a0 X) (nz B b0 Y),Finsupp.add_apply]
  change (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
    (A*B)*(∏q∈S,(q+1)) ∣ 2^k*3^b*∏q∈S,q) ↔ W.factorization 3≤b ∧ ∀ r∈X∪Y,W.factorization r≤1 at whole
  dsimp only
  rw [whole]
  change (W.factorization 3≤b ∧ _) ↔ _
  constructor
  · rintro ⟨budget,cap⟩
    have sep := separate_sources prX (fun _ h => valuation_mem leastX rootX edgeX h)
      (fun _ h => valuation_mem leastY rootY edgeY h) (by
        intro r h hd
        have rp := ((Finset.mem_union.mp h).elim (prX r) (prY r)).1
        have lo := (rp.pow_dvd_iff_le_factorization (nz (A*B) (Nat.mul_pos a0 b0) (X∪Y))).mp hd
        change 2≤W.factorization r at lo
        exact (by have hi := cap r h; omega : False))
    refine ⟨sep,(sum sep 3) ▸ budget,?_,?_⟩
    · intro r h
      have hi := cap r (Finset.mem_union_left _ h)
      change W.factorization r≤1 at hi
      rw [sum sep] at hi
      exact (Nat.le_add_right _ _).trans hi
    · intro r h
      have hi := cap r (Finset.mem_union_right _ h)
      change W.factorization r≤1 at hi
      rw [sum sep] at hi
      exact (Nat.le_add_left _ _).trans hi
  · rintro ⟨sep,budget,cx,cy⟩
    refine ⟨(sum sep 3).symm ▸ budget,?_⟩
    intro r hr
    rw [sum sep]
    rcases Finset.mem_union.mp hr with h|h
    · have z : V.factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd => Finset.disjoint_left.mp sep h (sources_in_support rootY edgeY b0.ne' (prX r h).1 (prX r h).2 hd))
      simpa [z] using cx r h
    · have z : U.factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd => Finset.disjoint_left.mp sep (sources_in_support rootX edgeX a0.ne' (prY r h).1 (prY r h).2 hd) h)
      simpa [z] using cy r h


lemma canonical_support (D : ℕ) (hD : 0<D) :
    let U := (Finset.Icc 4 D).filter Nat.Prime
    let C := U.filter (fun p => ∀ S∈U.powerset,
      D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    (∀ q∈C,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C) ∧
    (∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C⊆S := by
  classical
  obtain ⟨K,pr,root,edge,least⟩ := least_support D hD
  let U := (Finset.Icc 4 D).filter Nat.Prime
  let C := U.filter (fun p => ∀ S∈U.powerset,
    D.primeFactors.filter (3<·) ⊆ S →
    (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  have sub : K⊆U := by
    intro p h
    obtain ⟨hp,h3,hd⟩ := pr p h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3,hd⟩,hp⟩
  have eq : C=K := by
    ext p
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2 K (Finset.mem_powerset.mpr sub)
        (fun r hr => root r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
        (fun q hq r hr => edge q hq r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
    · intro h
      exact Finset.mem_filter.mpr ⟨sub h,fun S _ hr he => least S
        (fun _ hp h3 => hr (Finset.mem_filter.mpr ⟨hp,h3⟩))
        (fun q hq _ hp h3 => he q hq (Finset.mem_filter.mpr ⟨hp,h3⟩)) h⟩
  subst K
  exact ⟨pr,root,edge,least⟩
lemma extension {x : ℕ} (hx : 1<x) {p : ℕ} (hp : p.Prime) (po : Odd p) (j : ℕ) :
    let D := fun i : ℕ => x^(p^i)+1
    let Q := D (j+1)/D j
    D (j+1)=D j*Q ∧ 1<Q := by
  let y := x^(p^j)
  have yp : 1<y := Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) hx
  have dvd : y+1∣y^p+1 := by simpa using po.nat_add_dvd_pow_add_pow y 1
  have f := Nat.div_mul_cancel dvd
  have more : y<y^p := by simpa using Nat.pow_lt_pow_right yp hp.one_lt
  dsimp only
  rw [pow_succ p j,pow_mul]
  change y^p+1=(y+1)*((y^p+1)/(y+1)) ∧ _
  refine ⟨by simpa [mul_comm] using f.symm,?_⟩
  change 1<(y^p+1)/(y+1)
  by_contra! h
  have z := Nat.mul_le_mul_right (y+1) h
  omega

lemma tower_dvd {x p i j : ℕ} (po : Odd p) (le : i≤j) :
    x^(p^i)+1∣x^(p^j)+1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_mul]
  simpa using (po.pow (n:=d)).nat_add_dvd_pow_add_pow (x^(p^i)) 1

lemma seed_residue (t : ℕ) (p : ℕ) (j : ℕ) :
    let D := 2^(8*2^t*p^j)+1
    (p≠0 → ¬2∣D) ∧ ¬3∣D := by
  let a := 8*2^t*p^j
  constructor
  · intro hp
    have pos : 0<a := by dsimp [a]; exact Nat.mul_pos (by positivity) (pow_pos (Nat.pos_of_ne_zero hp) _)
    exact ((Even.pow_of_ne_zero (by decide : Even (2:ℕ)) pos.ne').add_one).not_two_dvd_nat
  · have exp : a=2*(4*2^t*p^j) := by dsimp [a]; ring
    have M : 2^a ≡ 1 [MOD 3] := by
      rw [exp,pow_mul]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (4*2^t*p^j)
    have v := M.add_right 1
    change (2^a+1)%3=2 at v
    change ¬3∣2^a+1
    omega

lemma supported_root {D : ℕ} (hD : 1<D) (n2 : ¬2∣D) (n3 : ¬3∣D)
    {C : Finset ℕ} (root : ∀ q∈D.primeFactors, 3<q → q∈C) : C.Nonempty := by
  have hp := Nat.minFac_prime (by omega : D≠1)
  have hd := Nat.minFac_dvd D
  have gt : 3<D.minFac := by
    have ge := hp.two_le
    by_contra! bad
    rcases (by omega : D.minFac=2 ∨ D.minFac=3) with e|e
    · exact n2 (e ▸ hd)
    · exact n3 (e ▸ hd)
  exact ⟨_,root _ (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩) gt⟩

lemma eventually_avoid (C : ℕ → Finset ℕ) (sep : ∀ i j : ℕ, i<j → Disjoint (C i) (C j)) (B : ℕ) :
    ∃ N, ∀ i≥N, ∀ r∈C i,B<r := by
  classical
  let first := fun r : ℕ => if h : ∃ i,r∈C i then Nat.find h else 0
  refine ⟨(∑ r∈Finset.range (B+1),first r)+1,?_⟩
  intro i hi r hr
  by_contra! small
  have ex : ∃ j,r∈C j := ⟨i,hr⟩
  have mem : r∈C (first r) := by simpa [first,ex] using Nat.find_spec ex
  have rr : r∈Finset.range (B+1) := Finset.mem_range.mpr (by omega)
  have cap : first r≤∑ a∈Finset.range (B+1),first a := Finset.single_le_sum (fun a _ => Nat.zero_le (first a)) rr
  exact Finset.disjoint_left.mp (sep _ _ (by omega : first r < i)) mem hr

lemma stable_budget (w : ℕ → ℕ) (mono : Monotone w) {b : ℕ} (bound : ∀ j,w j≤b) :
    ∃ N, ∀ j≥N,w (j+1)=w j := by
  classical
  let R := (Finset.range (b+1)).filter fun k => ∃ j,w j=k
  have ne : R.Nonempty := ⟨w 0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := bound 0; omega),0,rfl⟩⟩
  obtain ⟨N,hN⟩ := (Finset.mem_filter.mp (Finset.max'_mem R ne)).2
  refine ⟨N,fun j hj => ?_⟩
  have big : w (j+1)∈R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := bound (j+1); omega),j+1,rfl⟩
  have h := Finset.le_max' R _ big
  have lo := mono hj
  have inc : w j≤w (j+1) := mono (Nat.le_succ j)
  omega


lemma pure_leaf {D : ℕ} {C : Finset ℕ} (non : C.Nonempty)
    (pr : ∀ q∈C,q.Prime ∧ 3<q)
    (edge : ∀ q∈C, ∀ r∈(q+1).primeFactors, 3<r → r∈C)
    (hD : 0<D) (zero : (D*∏q∈C,(q+1)).factorization 3=0) :
    (∀ q∈C,q%3=1) ∧ ∃ e : ℕ, e.Prime ∧ C.min' non+1=2^e := by
  classical
  have nd : ¬3∣D*∏q∈C,(q+1) := by
    intro h
    have v := Nat.prime_three.factorization_pos_of_dvd
      (mul_ne_zero hD.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))) h
    change 0<(D*∏q∈C,(q+1)).factorization 3 at v
    omega
  have n3 {q : ℕ} (hq : q∈C) : ¬3∣q+1 :=
    fun h => nd ((h.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left D)
  refine ⟨?_,?_⟩
  · intro q hq
    have a := n3 hq
    have b : ¬3∣q := fun h => (by have := (pr q hq).2; omega : 3≠q)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp h)
    omega
  · let m := C.min' non
    have mem : m∈C := Finset.min'_mem C non
    let z := ordCompl[2] (m+1)
    have n0 : m+1≠0 := by omega
    have zz : z=1 := by
      by_contra nz
      have pp := Nat.minFac_prime nz
      have dv := Nat.minFac_dvd z
      have d := dv.trans (Nat.ordCompl_dvd (m+1) 2)
      have two : z.minFac≠2 := fun e => (show ¬2∣z from Nat.not_dvd_ordCompl Nat.prime_two n0) (by simpa only [e] using dv)
      have three : z.minFac≠3 := fun e => (n3 mem) (e ▸ d)
      have gt : 3<z.minFac := by have := pp.two_le; omega
      have hm := edge m mem _ (Nat.mem_primeFactors.mpr ⟨pp,d,n0⟩) gt
      have lower := Finset.min'_le C _ hm
      obtain ⟨mp,m3⟩ := pr m mem
      exact (not_lt_of_ge lower) (strict_edge mp m3 pp gt d)
    have eq := Nat.ordProj_mul_ordCompl_eq_self (m+1) 2
    change 2^(m+1).factorization 2*z=m+1 at eq
    rw [zz,mul_one] at eq
    have mm : mersenne ((m+1).factorization 2)=m := by unfold mersenne; omega
    have prime : (mersenne ((m+1).factorization 2)).Prime := by rw [mm]; exact (pr m mem).1
    exact ⟨_,prime.of_mersenne,eq.symm⟩


section
variable (C : ℕ → Finset ℕ)
lemma support_div (spec : ∀ D : ℕ, 0<D →
    (∀ q∈C D,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C D) ∧
    (∀ q∈C D, ∀ r∈(q+1).primeFactors, 3<r → r∈C D) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C D⊆S) {A B : ℕ} (a : 0<A) (b : 0<B) (hd : A∣B) : C A⊆C B := by
  obtain ⟨_,_,_,least⟩ := spec A a
  obtain ⟨_,root,edge,_⟩ := spec B b
  exact least (C B) (fun r hr => root r (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hr,(Nat.dvd_of_mem_primeFactors hr).trans hd,b.ne'⟩)) edge

lemma product_support (spec : ∀ D : ℕ, 0<D →
    (∀ q∈C D,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C D) ∧
    (∀ q∈C D, ∀ r∈(q+1).primeFactors, 3<r → r∈C D) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C D⊆S) {A B : ℕ} (a : 0<A) (b : 0<B) : C (A*B)=C A∪C B := by
  apply Finset.Subset.antisymm
  · obtain ⟨_,_,_,least⟩ := spec (A*B) (Nat.mul_pos a b)
    obtain ⟨_,ra,ea,_⟩ := spec A a
    obtain ⟨_,rb,eb,_⟩ := spec B b
    apply least
    · intro p hp h3
      rw [Nat.primeFactors_mul a.ne' b.ne',Finset.mem_union] at hp
      exact Finset.mem_union.mpr (hp.imp (fun h => ra _ h h3) (fun h => rb _ h h3))
    · intro q hq r hr h3
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hq).imp
        (fun h => ea q h r hr h3) (fun h => eb q h r hr h3))
  · exact Finset.union_subset (support_div C spec a (Nat.mul_pos a b) (dvd_mul_right _ _))
      (support_div C spec b (Nat.mul_pos a b) (dvd_mul_left _ _))

lemma disjoint_cost (spec : ∀ D : ℕ, 0<D →
    (∀ q∈C D,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C D) ∧
    (∀ q∈C D, ∀ r∈(q+1).primeFactors, 3<r → r∈C D) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C D⊆S) {A B : ℕ} (a : 0<A) (b : 0<B) (sep : Disjoint (C A) (C B)) :
    let w := fun D : ℕ => (D*∏q∈C D,(q+1)).factorization 3
    w (A*B)=w A+w B := by
  have eq : (A*B)*(∏q∈C (A*B),(q+1))=(A*(∏q∈C A,(q+1)))*(B*(∏q∈C B,(q+1))) := by
    rw [product_support C spec a b,Finset.prod_union sep]; ring
  dsimp only
  rw [eq,Nat.factorization_mul (mul_ne_zero a.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)))
    (mul_ne_zero b.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))),Finsupp.add_apply]

lemma feasible_split (spec : ∀ D : ℕ, 0<D →
    (∀ q∈C D,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C D) ∧
    (∀ q∈C D, ∀ r∈(q+1).primeFactors, 3<r → r∈C D) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C D⊆S) {A B b : ℕ} (a : 0<A) (z : 0<B) {S : Finset ℕ} {k : ℕ}
    (ps : ∀ q∈S,q.Prime ∧ 3<q) (dv : (A*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q) :
    let w := fun D : ℕ => (D*∏q∈C D,(q+1)).factorization 3
    Disjoint (C A) (C B) ∧ w A+w B≤b := by
  obtain ⟨pa,ra,ea,la⟩ := spec A a
  obtain ⟨pb,rb,eb,lb⟩ := spec B z
  have h := split_ledger (b:=b) a z (fun q h => ⟨(pa q h).1,(pa q h).2.1⟩)
    (fun q h => ⟨(pb q h).1,(pb q h).2.1⟩) ra rb ea eb la lb
  obtain ⟨dis,cap,_,_⟩ := h.mp ⟨S,ps,k,dv⟩
  exact ⟨dis,cap⟩

lemma pure_tower (spec : ∀ D : ℕ, 0<D →
    (∀ q∈C D,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C D) ∧
    (∀ q∈C D, ∀ r∈(q+1).primeFactors, 3<r → r∈C D) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C D⊆S) (D Q : ℕ → ℕ) {B b : ℕ} (bp : 0<B) (dp : ∀ j,0<D j)
    (qp : ∀ j,1<Q j ∧ ¬2∣Q j ∧ ¬3∣Q j)
    (grow : ∀ j,D (j+1)=D j*Q j)
    (viable : ∀ j, ∃ S : Finset ℕ,(∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
      (D j*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q) :
    let w := fun n : ℕ => (n*∏q∈C n,(q+1)).factorization 3
    (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) ∧
    (∀ j,w (D (j+1))=w (D j)+w (Q j)) ∧ (∀ j,w (D j)+w B≤b) ∧
    (∀ M : ℕ, ∃ N, ∀ j≥N, w (Q j)=0 ∧
      (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
      ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) := by
  classical
  let w := fun n : ℕ => (n*∏q∈C n,(q+1)).factorization 3
  have sp (j : ℕ) : Disjoint (C (D j)) (C (Q j)) := by
    obtain ⟨S,ps,k,dv⟩ := viable (j+1)
    have drop : (D j*Q j)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q := by
      rw [←grow j]; exact (mul_dvd_mul (dvd_mul_right (D (j+1)) B) dvd_rfl).trans dv
    exact (feasible_split C spec (dp j) (by have := (qp j).1; omega) ps drop).1
  have mon : Monotone fun j => C (D j) := monotone_nat_of_le_succ (fun j => by
    rw [grow j,product_support C spec (dp j) (by have := (qp j).1; omega)]
    exact Finset.subset_union_left)
  have pair (i j : ℕ) (lt : i < j) : Disjoint (C (Q i)) (C (Q j)) := by
    have small : C (Q i)⊆C (D (i+1)) := by
      rw [grow i,product_support C spec (dp i) (by have := (qp i).1; omega)]
      exact Finset.subset_union_right
    exact (sp j).mono_left (small.trans (mon (by omega : i+1≤j)))
  have add (j : ℕ) : w (D (j+1))=w (D j)+w (Q j) := by
    rw [grow j]; exact disjoint_cost C spec (dp j) (by have := (qp j).1; omega) (sp j)
  have cap (j : ℕ) : w (D j)+w B≤b := by
    obtain ⟨S,ps,k,dv⟩ := viable j
    exact (feasible_split C spec (dp j) bp ps dv).2
  obtain ⟨K,stable⟩ := stable_budget (fun j => w (D j))
    (monotone_nat_of_le_succ (fun j => by rw [add]; omega)) (fun j => (Nat.le_add_right _ _).trans (cap j))
  refine ⟨pair,add,cap,?_⟩
  intro M
  obtain ⟨J,avoid⟩ := eventually_avoid (fun j => C (Q j)) pair M
  refine ⟨max J K,?_⟩
  intro j hj
  have eq := stable j (by omega)
  have inc := add j
  have zero : w (Q j)=0 := by omega
  obtain ⟨pr,root,edge,_⟩ := spec (Q j) (by have := (qp j).1; omega)
  have non := supported_root (qp j).1 (qp j).2.1 (qp j).2.2 root
  obtain ⟨res,leaf⟩ := pure_leaf non (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) edge (by have := (qp j).1; omega) zero
  exact ⟨zero,fun r hr => ⟨avoid j (by omega) r hr,res r hr⟩,non,leaf⟩
lemma twin_leaves (spec : ∀ D : ℕ, 0<D →
    (∀ q∈C D,q.Prime ∧ 3<q ∧ q≤D) ∧ (∀ r∈D.primeFactors, 3<r → r∈C D) ∧
    (∀ q∈C D, ∀ r∈(q+1).primeFactors, 3<r → r∈C D) ∧
    ∀ S : Finset ℕ, (∀ r∈D.primeFactors, 3<r → r∈S) →
      (∀ q∈S, ∀ r∈(q+1).primeFactors, 3<r → r∈S) → C D⊆S) {D : ℕ} (big : 1<D) (comp : ¬ D.Prime) (n2 : ¬2∣D) (n3 : ¬3∣D)
    (zero : (D*∏q∈C D,(q+1)).factorization 3=0)
    {S : Finset ℕ} {k b : ℕ} (ps : ∀ q∈S,q.Prime ∧ 3<q)
    (dv : D*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q) :
    ∃ r∈C D, ∃ s∈C D, r≠s ∧
      (∃ e : ℕ,e.Prime ∧ r+1=2^e) ∧ ∃ e : ℕ,e.Prime ∧ s+1=2^e := by
  let f := D.minFac
  let g := D/f
  have fp : f.Prime := Nat.minFac_prime (by omega)
  have fd : f∣D := Nat.minFac_dvd D
  have eq : f*g=D := Nat.mul_div_cancel' fd
  have fbig : 1<f := fp.one_lt
  have gbig : 1<g := by
    by_contra! h
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp h) with z|o
    · rw [z,mul_zero] at eq; omega
    · rw [o,mul_one] at eq; exact comp (eq ▸ fp)
  have div : (f*g)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q := eq.symm ▸ dv
  have dis := (feasible_split C spec (by omega : 0<f) (by omega : 0<g) ps div).1
  have sum := disjoint_cost C spec (by omega : 0<f) (by omega : 0<g) dis
  dsimp only at sum
  rw [eq,zero] at sum
  have get (a : ℕ) (ab : 1<a) (ad : a∣D) (w : (a*∏q∈C a,(q+1)).factorization 3=0) :
      ∃ r∈C a, ∃ e : ℕ,e.Prime ∧ r+1=2^e := by
    obtain ⟨pr,root,edge,_⟩ := spec a (by omega)
    have ne := supported_root ab (fun h => n2 (h.trans ad)) (fun h => n3 (h.trans ad)) root
    exact ⟨_,Finset.min'_mem _ ne,(pure_leaf ne (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) edge (by omega) w).2⟩
  have gd : g∣D := eq ▸ dvd_mul_left g f
  obtain ⟨r,hr,er⟩ := get f fbig fd (by omega)
  obtain ⟨s,hs,es⟩ := get g gbig gd (by omega)
  exact ⟨r,support_div C spec (by omega) (by omega) fd hr,
    s,support_div C spec (by omega) (by omega) gd hs,
    fun e => Finset.disjoint_left.mp dis hr (e ▸ hs),er,es⟩
end


lemma canonical_pair {A B b : ℕ} (a0 : 0<A) (b0 : 0<B) :
  let C := fun D : ℕ =>
    let U := (Finset.Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let L := fun D : ℕ => D*∏q∈C D,(q+1)
  (∃ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
    (A*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q) ↔
  Disjoint (C A) (C B) ∧ (L A).factorization 3+(L B).factorization 3≤b ∧
  (∀ r∈C A,(L A).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1) := by
  obtain ⟨pa,ra,ea,la⟩ := canonical_support A a0
  obtain ⟨pb,rb,eb,lb⟩ := canonical_support B b0
  exact split_ledger a0 b0 (fun q h => ⟨(pa q h).1,(pa q h).2.1⟩)
    (fun q h => ⟨(pb q h).1,(pb q h).2.1⟩) ra rb ea eb la lb

lemma expensive_layers (a w : ℕ → ℕ) (step : ∀ j, a (j+1)=a j+w j)
    (bound : ∀ j,a j≤763) (n : ℕ) :
    ((Finset.range n).filter fun j => 0<w j).card≤763 := by
  have sum (m : ℕ) : (∑ j∈Finset.range m,w j)+a 0=a m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,step m]; omega
  have le : (∑ j∈Finset.range n,if 0<w j then 1 else 0)≤∑ j∈Finset.range n,w j :=
    Finset.sum_le_sum fun j _ => by split <;> omega
  rw [Finset.sum_boole] at le
  simp only [Nat.cast_id] at le
  have total := sum n
  have cap := bound n
  omega

lemma ramification {p x : ℕ} (hp : p.Prime) (po : Odd p) (h : p∣x+1) :
    p^2∣x^p+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hx : ¬p∣x := fun d => hp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr h)
  have v := padicValNat.pow_add_pow po h hx po
  rw [one_pow,padicValNat.self hp.one_lt] at v
  have u : 1≤padicValNat p (x+1) :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero x)).mp (by simpa using h)
  have two : 2≤padicValNat p (x^p+1) := by rw [v]; omega
  exact (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero (x^p))).mpr two

lemma no_root_square {A B p k b : ℕ} {S : Finset ℕ}
    (ps : ∀ q∈S,q.Prime ∧ 3<q)
    (dv : (A*B)*(∏q∈S,(q+1))∣2^k*3^b*∏q∈S,q)
    (hp : p.Prime) (p3 : 3<p) (sq : p^2∣A) : False := by
  have cop := (((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right b)
  have sf : Squarefree (∏q∈S,q) := Finset.squarefree_prod_of_pairwise_isCoprime (by
    intro i hi j hj ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ps i hi).1 (ps j hj).1).mpr ne))
    (fun i hi => (ps i hi).1.prime.squarefree)
  have two := (cop.pow_left 2).dvd_of_dvd_mul_left (((sq.mul_right B).mul_right _).trans dv)
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (by simpa only [pow_two] using two)

set_option maxRecDepth 4096 in
lemma fixed_cost {C : Finset ℕ} (root : ∀ r∈(3^764+1).primeFactors, 3<r → r∈C) :
    0<((3^764+1)*∏q∈C,(q+1)).factorization 3 := by
  have b : 0<(3:ℕ)^764+1 := Nat.add_pos_right _ Nat.one_pos
  have h : 41∈C := root 41 (Nat.mem_primeFactors.mpr ⟨by decide,by decide +kernel,b.ne'⟩) (by decide)
  have edge : 3∣∏q∈C,(q+1) := (show 3∣41+1 by decide).trans (Finset.dvd_prod_of_mem (fun q => q+1) h)
  exact Nat.prime_three.factorization_pos_of_dvd
    (mul_ne_zero b.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))) (edge.mul_left _)

lemma complete_rows (t p j : ℕ) (h : t+3∈({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ)) (po : Odd p)
    (S : Finset ℕ) (ps : ∀ q∈S,q.Prime ∧ 3<q) (k : ℕ) :
    ¬ ((2^(8*2^t*p^j)+1)*(3^764+1))*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
  intro dv
  apply FermatSeeds.checked_fermat_levels (t+3) h S ps k
  have exp : 8*2^t=2^(t+3) := by rw [pow_add]; ring
  have d : 2^(2^(t+3))+1∣2^(8*2^t*p^j)+1 := by
    rw [exp,pow_mul]
    simpa using (po.pow (n:=j)).nat_add_dvd_pow_add_pow (2^(2^(t+3))) 1
  exact (mul_dvd_mul (mul_dvd_mul d dvd_rfl) dvd_rfl).trans dv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3 := by
  classical
  intro primeTower compositeTower t p hp h2 guard
  have po := hp.odd_of_ne_two h2
  by_cases ram : p∣2^(8*2^t)+1
  · have p3 : 3<p := by
      have g := hp.two_le
      have ne3 : p≠3 := by
        intro e
        subst p
        apply (seed_residue t 3 0).2
        simpa only [pow_zero,mul_one] using ram
      omega
    refine ⟨1,by decide,?_⟩
    intro S ps k dv
    apply no_root_square ps dv hp p3
    simpa only [pow_one,pow_mul] using ramification hp po ram
  by_cases row : t+3∈({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ)
  · exact ⟨1,by decide,complete_rows t p 1 row po⟩
  by_cases mixed : t=0 ∧ p∈({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)
  · obtain ⟨rfl,sel⟩ := mixed
    exact FermatSeeds.mixed_at_0 p sel
  by_cases extra : t=11 ∧ p=3
  · obtain ⟨rfl,rfl⟩ := extra
    exact FermatSeeds.mixed_at_11 3 (by decide)
  have m0 : t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ) := fun a b => mixed ⟨a,b⟩
  have m11 : t=11 → p≠3 := fun a b => extra ⟨a,b⟩
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  have bp : 0<B := Nat.add_pos_right (3^764) Nat.one_pos
  have dp (j : ℕ) : 0<D j := Nat.succ_pos _
  have grow (j : ℕ) : D (j+1)=D j*Q j ∧ 1<Q j := by
    have hx : 1<(2:ℕ)^(8*2^t) := Nat.one_lt_pow (by positivity) (by decide)
    simpa only [←pow_mul,D,Q] using extension hx hp po j
  have qd (j : ℕ) : Q j∣D (j+1) := by
    rw [(grow j).1]; exact dvd_mul_left _ _
  have qp (j : ℕ) : 1<Q j ∧ ¬2∣Q j ∧ ¬3∣Q j := by
    have r := seed_residue t p (j+1)
    exact ⟨(grow j).2,fun h => r.1 hp.ne_zero (h.trans (qd j)),fun h => r.2 (h.trans (qd j))⟩
  by_contra neg
  have viable (j : ℕ) : ∃ S : Finset ℕ,(∀ q∈S,q.Prime ∧ 3<q) ∧ ∃ k : ℕ,
      (D j*B)*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q := by
    have h : ¬ ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
        ¬ (D (j+1)*B)*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q :=
      fun no => neg ⟨j+1,Nat.succ_pos _,no⟩
    push Not at h
    obtain ⟨S,ps,k,dv⟩ := h
    have up : D j∣D (j+1) := by rw [(grow j).1]; exact dvd_mul_right _ _
    exact ⟨S,ps,k,(mul_dvd_mul (mul_dvd_mul up dvd_rfl) dvd_rfl).trans dv⟩
  obtain ⟨sep,add,cap,tail⟩ := pure_tower C (fun d h => canonical_support d h) D Q bp dp qp
    (fun j => (grow j).1) viable
  obtain ⟨_,root,_,_⟩ := canonical_support B bp
  have fixed : 0<(L B).factorization 3 := fixed_cost root
  have costly (n : ℕ) : ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763 :=
    expensive_layers (fun j => (L (D j)).factorization 3) (fun j => (L (Q j)).factorization 3)
      add (fun j => by have h := cap j; change (L (D j)).factorization 3+(L B).factorization 3≤764 at h; omega) n
  have tail' (M : ℕ) : ∃ N, ∀ j≥N,(∀ r∈C (Q j),M<r ∧ r%3=1) ∧
      ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e := by
    obtain ⟨N,h⟩ := tail M
    exact ⟨N,fun j hj => (h j hj).2⟩
  have finish (bad : ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))) : False := by
    obtain ⟨j,_,fail⟩ := bad
    exact fail ((canonical_pair (b:=764) (dp j) bp).mp (viable j))
  by_cases prime : ∃ K, ∀ j≥K,(Q j).Prime
  · exact finish (primeTower t p hp h2 guard ram row m0 m11 sep costly tail' prime)
  · apply finish
    apply compositeTower t p hp h2 guard ram row m0 m11 sep costly tail'
    intro K
    obtain ⟨N,later⟩ := tail 0
    push Not at prime
    obtain ⟨j,hj,comp⟩ := prime (max K N)
    have zero := (later j (by omega)).1
    obtain ⟨S,ps,k,dv⟩ := viable (j+1)
    have qdiv : Q j*(∏q∈S,(q+1))∣2^k*3^764*∏q∈S,q :=
      (mul_dvd_mul ((qd j).trans (dvd_mul_right _ B)) dvd_rfl).trans dv
    exact ⟨j,by omega,comp,twin_leaves C (fun d h => canonical_support d h) (qp j).1 comp
      (qp j).2.1 (qp j).2.2 zero ps qdiv⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
