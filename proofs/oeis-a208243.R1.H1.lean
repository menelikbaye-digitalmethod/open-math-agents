import OMAReductions.R_oeis_a208243_R1

open OMA.S_oeis_a208243
open Finset

/-- Practical in the divisor-sum form. -/
private def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

-- In descending order, a divisor can be added once the smaller divisors
-- already represent all values up to one below it.
private def covering : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∉ ds ∧ d ≤ ds.sum+1) && covering ds

private theorem covers (ds : List ℕ) (h : covering ds = true) (k : ℕ) (hk : k ≤ ds.sum) :
    ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hd⟩, hds⟩ := h
    simp only [List.sum_cons] at hk
    rw [List.toFinset_cons]
    by_cases ht : k ≤ ds.sum
    · obtain ⟨s, hs, he⟩ := ih hds k ht
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hds (k-d) (by omega)
      have hn : d ∉ s := fun hm => hf (List.mem_toFinset.mp (hs hm))
      exact ⟨insert d s, Finset.insert_subset_insert _ hs, by rw [Finset.sum_insert hn, he]; omega⟩


private def Complete (S : Finset ℕ) : Prop :=
  ∀ k ≤ ∑ d ∈ S, d, ∃ t : Finset ℕ, t ⊆ S ∧ ∑ d ∈ t, d = k

private theorem grow (A E : Finset ℕ) (ha : Complete A)
    (hb : ∀ d ∈ E, d ≤ (∑ x ∈ A, x)+1) : Complete (E ∪ A) := by
  induction E using Finset.induction_on with
  | empty => simpa using ha
  | @insert d E hd ih =>
    have h := ih (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    rw [Finset.insert_union]
    by_cases hd' : d ∈ E ∪ A
    · simpa only [Finset.insert_eq_of_mem hd'] using h
    intro k hk
    rw [Finset.sum_insert hd'] at hk
    by_cases hk' : k ≤ ∑ x ∈ E ∪ A, x
    · obtain ⟨t, ht, hv⟩ := h k hk'
      exact ⟨t, ht.trans (Finset.subset_insert _ _), hv⟩
    · have hd0 := hb d (Finset.mem_insert_self d E)
      have hs : (∑ x ∈ A, x) ≤ ∑ x ∈ E ∪ A, x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      obtain ⟨t, ht, hv⟩ := h (k-d) (by omega)
      have hdt : d ∉ t := fun hh => hd' (ht hh)
      exact ⟨insert d t, Finset.insert_subset_insert _ ht, by rw [Finset.sum_insert hdt, hv]; omega⟩

private theorem covered_sum {ds : List ℕ} (h : covering ds = true) :
    (∑ d ∈ ds.toFinset, d) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : d ∉ ds.toFinset := fun hmem => h.1.1 (List.mem_toFinset.mp hmem)
    rw [List.toFinset_cons, Finset.sum_insert hd, List.sum_cons, ih h.2]

private def checkDivs (m : ℕ) (ds : List ℕ) := covering ds &&
  decide (0 < m ∧ m ≤ ds.sum) && ds.all (fun d => decide (d ∣ m))

private theorem practicalOf {m : ℕ} {ds : List ℕ} (h : checkDivs m ds = true) : Practical m := by
  simp only [checkDivs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hm, hsum⟩, hdiv⟩ := h
  have htotal := covered_sum hc
  rw [← htotal] at hsum
  have hsub : ds.toFinset ⊆ m.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨hdiv x (List.mem_toFinset.mp hx), hm.ne'⟩
  have hcover : Complete ds.toFinset := fun k hk => covers ds hc k (hk.trans htotal.le)
  have he := grow ds.toFinset m.divisors hcover (fun d hd =>
    (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans (by omega))
  rw [Finset.union_eq_left.mpr hsub] at he
  exact ⟨hm, he⟩


private theorem factorialValue : Nat.factorial 255 = 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e4580000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

private def smallTest (q : ℕ) : Bool :=
  if q ≤ 255 then decide (2 ≤ q ∧ q.gcd (Nat.factorial (q - 1)) = 1) else decide (q < 65536 ∧ q.gcd 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e4580000000000000000000000000000000000000000000000000000000000000 = 1)

private theorem smallSound {q : ℕ} (h : smallTest q = true) : q.Prime := by
  unfold smallTest at h
  split at h
  · rename_i hl0
    obtain ⟨h2, hg0⟩ : 2 ≤ q ∧ q.gcd (Nat.factorial (q - 1)) = 1 := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
    intro p hp hsq hd
    have hlt : q.sqrt < q := Nat.sqrt_lt_self (by omega)
    have ff := Nat.dvd_factorial (by omega : 0 < p) (by omega : p ≤ q - 1)
    have hh := Nat.dvd_gcd hd ff
    rw [hg0, Nat.dvd_one] at hh
    omega
  · rename_i hl
    obtain ⟨hq,hg⟩ : q < 65536 ∧ q.gcd (Nat.factorial 255) = 1 := by rw [factorialValue]; exact of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro p hp hsq hd
    have hlt : q.sqrt < 256 := Nat.sqrt_lt.mpr (by omega)
    have ff := Nat.dvd_factorial (by omega : 0 < p) (by omega : p ≤ 255)
    have hh := Nat.dvd_gcd hd ff
    rw [hg,Nat.dvd_one] at hh
    omega

private def practicalValueWord (j : ℕ) : ℕ :=
  (if j < 1 then 0x984421cd2683218cc451281007e2d160a04e211007036150a0401e0e0502410040180802 else 0x7439dccd067a6932)

private def practicalValue (i : ℕ) := (practicalValueWord (i/32) >>> (9*(i%32))) % 512

private theorem practical_0 : Practical (practicalValue 0) := practicalOf (m:=2) (ds:=[2,1]) (by decide +kernel)
private theorem practical_1 : Practical (practicalValue 1) := practicalOf (m:=4) (ds:=[4,2,1]) (by decide +kernel)
private theorem practical_2 : Practical (practicalValue 2) := practicalOf (m:=6) (ds:=[6,3,2,1]) (by decide +kernel)
private theorem practical_3 : Practical (practicalValue 3) := practicalOf (m:=8) (ds:=[8,4,2,1]) (by decide +kernel)
private theorem practical_4 : Practical (practicalValue 4) := practicalOf (m:=16) (ds:=[16,8,4,2,1]) (by decide +kernel)
private theorem practical_5 : Practical (practicalValue 5) := practicalOf (m:=18) (ds:=[18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_6 : Practical (practicalValue 6) := practicalOf (m:=20) (ds:=[20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_7 : Practical (practicalValue 7) := practicalOf (m:=28) (ds:=[28,14,7,4,2,1]) (by decide +kernel)
private theorem practical_8 : Practical (practicalValue 8) := practicalOf (m:=30) (ds:=[30,15,10,6,5,3,2,1]) (by decide +kernel)
private theorem practical_9 : Practical (practicalValue 9) := practicalOf (m:=32) (ds:=[32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_10 : Practical (practicalValue 10) := practicalOf (m:=40) (ds:=[40,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_11 : Practical (practicalValue 11) := practicalOf (m:=42) (ds:=[42,21,14,7,6,3,2,1]) (by decide +kernel)
private theorem practical_12 : Practical (practicalValue 12) := practicalOf (m:=54) (ds:=[54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_13 : Practical (practicalValue 13) := practicalOf (m:=56) (ds:=[56,28,14,8,7,4,2,1]) (by decide +kernel)
private theorem practical_14 : Practical (practicalValue 14) := practicalOf (m:=64) (ds:=[64,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_15 : Practical (practicalValue 15) := practicalOf (m:=66) (ds:=[66,33,22,11,6,3,2,1]) (by decide +kernel)
private theorem practical_16 : Practical (practicalValue 16) := practicalOf (m:=78) (ds:=[78,39,26,13,6,3,2,1]) (by decide +kernel)
private theorem practical_17 : Practical (practicalValue 17) := practicalOf (m:=80) (ds:=[80,40,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_18 : Practical (practicalValue 18) := practicalOf (m:=88) (ds:=[88,44,22,11,8,4,2,1]) (by decide +kernel)
private theorem practical_19 : Practical (practicalValue 19) := practicalOf (m:=90) (ds:=[90,45,30,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_20 : Practical (practicalValue 20) := practicalOf (m:=126) (ds:=[126,63,42,21,18,14,9,7,6,3,2,1]) (by decide +kernel)
private theorem practical_21 : Practical (practicalValue 21) := practicalOf (m:=128) (ds:=[128,64,32,16,8,4,2,1]) (by decide +kernel)
private theorem practical_22 : Practical (practicalValue 22) := practicalOf (m:=160) (ds:=[160,80,40,32,20,16,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_23 : Practical (practicalValue 23) := practicalOf (m:=162) (ds:=[162,81,54,27,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_24 : Practical (practicalValue 24) := practicalOf (m:=196) (ds:=[196,98,49,28,14,7,4,2,1]) (by decide +kernel)
private theorem practical_25 : Practical (practicalValue 25) := practicalOf (m:=198) (ds:=[198,99,66,33,22,18,11,9,6,3,2,1]) (by decide +kernel)
private theorem practical_26 : Practical (practicalValue 26) := practicalOf (m:=200) (ds:=[200,100,50,40,25,20,10,8,5,4,2,1]) (by decide +kernel)
private theorem practical_27 : Practical (practicalValue 27) := practicalOf (m:=208) (ds:=[208,104,52,26,16,13,8,4,2,1]) (by decide +kernel)
private theorem practical_28 : Practical (practicalValue 28) := practicalOf (m:=210) (ds:=[210,105,70,42,35,30,21,15,14,10,7,6,5,3,2,1]) (by decide +kernel)
private theorem practical_29 : Practical (practicalValue 29) := practicalOf (m:=270) (ds:=[270,135,90,54,45,30,27,18,15,10,9,6,5,3,2,1]) (by decide +kernel)
private theorem practical_30 : Practical (practicalValue 30) := practicalOf (m:=272) (ds:=[272,136,68,34,17,16,8,4,2,1]) (by decide +kernel)
private theorem practical_31 : Practical (practicalValue 31) := practicalOf (m:=304) (ds:=[304,152,76,38,19,16,8,4,2,1]) (by decide +kernel)
private theorem practical_32 : Practical (practicalValue 32) := practicalOf (m:=306) (ds:=[306,153,102,51,34,18,17,9,6,3,2,1]) (by decide +kernel)
private theorem practical_33 : Practical (practicalValue 33) := practicalOf (m:=308) (ds:=[308,154,77,44,28,22,14,11,7,4,2,1]) (by decide +kernel)
private theorem practical_34 : Practical (practicalValue 34) := practicalOf (m:=414) (ds:=[414,207,138,69,46,23,18,9,6,3,2,1]) (by decide +kernel)
private theorem practical_35 : Practical (practicalValue 35) := practicalOf (m:=416) (ds:=[416,208,104,52,32,26,16,13,8,4,2,1]) (by decide +kernel)
private theorem practical_36 : Practical (practicalValue 36) := practicalOf (m:=460) (ds:=[460,230,115,92,46,23,20,10,5,4,2,1]) (by decide +kernel)
private theorem practical_37 : Practical (practicalValue 37) := practicalOf (m:=462) (ds:=[462,231,154,77,66,42,33,22,21,14,11,7,6,3,2,1]) (by decide +kernel)
private theorem practical_38 : Practical (practicalValue 38) := practicalOf (m:=464) (ds:=[464,232,116,58,29,16,8,4,2,1]) (by decide +kernel)

private theorem practicalAt (j : Fin 39) : Practical (practicalValue j.val) := by
  fin_cases j
  · exact practical_0
  · exact practical_1
  · exact practical_2
  · exact practical_3
  · exact practical_4
  · exact practical_5
  · exact practical_6
  · exact practical_7
  · exact practical_8
  · exact practical_9
  · exact practical_10
  · exact practical_11
  · exact practical_12
  · exact practical_13
  · exact practical_14
  · exact practical_15
  · exact practical_16
  · exact practical_17
  · exact practical_18
  · exact practical_19
  · exact practical_20
  · exact practical_21
  · exact practical_22
  · exact practical_23
  · exact practical_24
  · exact practical_25
  · exact practical_26
  · exact practical_27
  · exact practical_28
  · exact practical_29
  · exact practical_30
  · exact practical_31
  · exact practical_32
  · exact practical_33
  · exact practical_34
  · exact practical_35
  · exact practical_36
  · exact practical_37
  · exact practical_38

private def iaWord (j : ℕ) : ℕ :=
  (if j < 47 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 0x2040081001000040081000081001000040001000000000 else 0x144142040040001000040142040081001002040001002040) else (if j < 3 then 0x102040002040081001002040081000144081000081001005 else (if j < 4 then 0x51020400020400400010081c7081005144081000040005 else 0x400010081ca142040107081000040081000081002040081))) else (if j < 8 then (if j < 6 then 0x20400810050810020400400041c2040081005144142040 else (if j < 7 then 0x10020400081c2040005102040202040040142040081001 else 0x81001010081001008081005105081001000040142040081)) else (if j < 9 then 0x8100204010e081002040145110207081000144142040 else (if j < 10 then 0x81005107081000040081002040002040081005102040081 else 0x1440810050810020400402051020400020400810010001ca)))) else (if j < 17 then (if j < 14 then (if j < 12 then 0x40040081005081001002040081005081005102040142040 else (if j < 13 then 0x100041608100028e1420401d808100510a202040040142 else 0x810010000401451050810010000402071c5081005102040)) else (if j < 15 then 0x40081002040040142040144081020081001008144145105 else (if j < 16 then 0x20400401441c204008100c081002040081001008144402 else 0x10e1451020400810001c7081000144081002040005102040))) else (if j < 20 then (if j < 18 then 0x28510a1441c2040081002040202040081002040040001005 else (if j < 19 then 0x80510204020204008100204014408100508100a382040007 else 0x14480a2850810071c2040145102040081000081002040040)) else (if j < 21 then 0x285144081002040005105081001000040081000081001000 else (if j < 22 then 0x8100510780510204040204008100204028a2073881c7144 else 0x1440810020400010050810020400400010202981420401ca))))) else (if j < 35 then (if j < 29 then (if j < 26 then (if j < 24 then 0x100810081c80810051050810020400400010001c7081005 else (if j < 25 then 0x14429d081001008081001005081002040040081020144081 else 0x402051081c7142040144081002040002040040002040040)) else (if j < 27 then 0x1d814204010a081000040207605144144282040001002 else (if j < 28 then 0x100204014428511808100204008100204014204028e081 else 0x810046cc14408100808100a485081007602040144382040))) else (if j < 32 then (if j < 30 then 0x400810020401c7142040144081000040001002040207590 else (if j < 31 then 0x204028a1451081c70810001444081c2040005120144642 else 0x810072820400041c2040081005081001000040081019081)) else (if j < 33 then 0x1c508100510204000100014440204008100e38204080a585 else (if j < 34 then 0x20510204014204010a08100004008100014450a282040007 else 0x10720510204014204008100101d2981442881d608100510e)))) else (if j < 41 then (if j < 38 then (if j < 36 then 0x400400810020402020400400041dd144081008081001000 else (if j < 37 then 0x14204008100100204000204028e1451081db08100010a142 else 0x81002040081005105081002040040081000040081008144)) else (if j < 39 then 0x10510714204004008100808100510508100204004064510c else (if j < 40 then 0x8100008100100508100760204014429028e0810081ca205 else 0x4040204014430e58204000a2880810071c5107145102040))) else (if j < 44 then (if j < 42 then 0x204008101008100100028e0810081ce74204010a402040 else (if j < 43 then 0x1420401c7081000144081002040001005081002040040001 else 0x1240810000400810002981420401ce08100510e202040040)) else (if j < 45 then 0x1051071420400400810050810020400402071c8081005105 else (if j < 46 then 0x81c5081005102040202040081002040144081008081005 else 0x400071d020714510814408100008100204004080e288081)))))) else (if j < 70 then (if j < 58 then (if j < 52 then (if j < 49 then (if j < 48 then 0x204074510204020204004014438808100100508100a282 else 0x30e2820400081c204020512014414204008100100510e081) else (if j < 50 then 0x8100100204014428204000102028a4051081c7402040144 else (if j < 51 then 0x400081c510a405102040942040040202040081004385 else 0x100204008100204000729028a1441c81c7081005144081))) else (if j < 55 then (if j < 53 then 0x14440a5820400072820400041e0081001008144081000081 else (if j < 54 then 0x4010a3081c20407451191442020400810051081c7081000 else 0x810101440810080810071c5144145102040001000040642)) else (if j < 56 then 0x28a0810081c7081000144081002040002040040004382040 else (if j < 57 then 0x204008100508100204004008101040e14204038e081000 else 0x142040040081005144402040040007488081004285107081)))) else (if j < 64 then (if j < 61 then (if j < 59 then 0x400020401ca144605107081002040081005081005102040 else (if j < 60 then 0x402070810001444051050810020400403081c5081005102 else 0x4051020406420400402072850810041c204000101040a142)) else (if j < 62 then 0x1441441d008100102014408100008100100008100100510a else (if j < 63 then 0x204000204008100100041820204040a1443a0207081010 else 0x510808100204010e1451020400810001c71441c5144081))) else (if j < 67 then (if j < 65 then 0x408051050810020400400046081c7081005144081002040 else (if j < 66 then 0x8101060204064a28510e2071c2040145105107081000 else 0x81c204000510204000204060a081000207081000144081)) else (if j < 68 then 0x40e08100028e0810081ca4081c5107405102040402040081 else (if j < 69 then 0x401444020400810051081e4142040116081002040142040 else 0x20510808100204008100100204014511058a081000207402))))) else (if j < 82 then (if j < 76 then (if j < 73 then (if j < 71 then 0x14414510508100100004008102038a142040207081000144 else (if j < 72 then 0x204008100808100438510708100204040a2820400071c8 else 0x810020400810000810010001122076c2040144605107081)) else (if j < 74 then 0x400810001444102990810081d0081005108081002040107 else (if j < 75 then 0x4004000100c2071442a214408100808100510510a142040 else 0x20729928e1441c81ca081005107802040040205102040002))) else (if j < 79 then (if j < 77 then 0x810041c204008102020780204014430204008100a602040 else (if j < 78 then 0x51442020400400041c2040081005081002040040007285 else 0x71d0081005110207081000144081000081001002040081)) else (if j < 80 then 0x40081002040005105081002040040144390144081019081 else (if j < 81 then 0x100810010191443020400810073881ca144605107081002 else 0x14204004000100511f6481c2040205102040142040144081)))) else (if j < 88 then (if j < 85 then (if j < 83 then 0x8100204014480510204000204028a7420401c7205105144 else (if j < 84 then 0x29d1441441d008100101d38a142040207081014144642040 else 0x81005107081000040081019081002040081002040207207)) else (if j < 86 then 0x1441451100810010000810071c510e145102040081000040 else (if j < 87 then 0x2040207588144144285081001002040005110081001000 else 0x8100c2076582881444081c5081005102040142040040081))) else (if j < 91 then (if j < 89 then 0x400810081c714204014408100004000100204000439038a else (if j < 90 then 0x102040081000040405108144402040081005102040142040 else 0x20204008100204014408100c0810010081ce2071c5124145)) else (if j < 92 then 0x40005102040002040040081000081001005107081002040 else (if j < 93 then 0x49008100429008100100c1444051080810020401443081c2 else 0x51200810020401ca65058510780a382040207)))))))

private def ia (i : ℕ) := (iaWord (i/32) >>> (6*(i%32))) % 64

private def ibWord (j : ℕ) : ℕ :=
  (if j < 47 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 0x430810c20420410810c20410c2042041081042041040000 else 0x1851830810810420410811830810c2042043081042043081) else (if j < 3 then 0x1430810430810c20420430810c20411850c20410c2042046 else (if j < 4 then 0x461430810430810810420492080c20461850c2041081046 else 0x8104204920b1830811480c20410810c20410c20430810c2))) else (if j < 8 then (if j < 6 then 0x430810c20460c20430810810452030810c2046185183081 else (if j < 7 then 0x420430810492030810461430812430810811830810c2042 else 0xc20420510c20420490c20461460c20420410811830810c2)) else (if j < 9 then 0x410c204308114f0c20430811861512480c2041185183081 else (if j < 10 then 0xc20461480c20410810c20430810430810c20461430810c2 else 0x1850c20460c20430810812461430810430810c204204120b)))) else (if j < 17 then (if j < 14 then (if j < 12 then 0x810810c20460c20420430810c20460c2046143081183081 else (if j < 13 then 0x420414570c20412cf1830812190c204614b243081081183 else 0xc20420410811861460c20420410812482060c2046143081)) else (if j < 15 then 0x810c20430810811830811850c20610c2042049185186146 else (if j < 16 then 0x430810811852030810c204d0c20430810c2042049185443 else 0x14f1861430810c20412080c20411850c2043081046143081))) else (if j < 20 then (if j < 18 then 0x2c614b1852030810c20430812430810c2043081081042046 else (if j < 19 then 0x8461430812430810c20430811850c20460c204b3c3081048 else 0x18584b2c60c20482030811861430810c20410c2043081081)) else (if j < 21 then 0x2c61850c20430810461460c20420410810c20410c2042041 else (if j < 22 then 0xc20461488461430814430810c20430812cb2483c9208185 else 0x1850c20430810420460c20430810810420612d918308120b))))) else (if j < 35 then (if j < 29 then (if j < 26 then (if j < 24 then 0x510c20492090c20461460c20430810810420412080c2046 else (if j < 25 then 0x1852de0c20420490c20420460c20430810810c20611850c2 else 0x812461492081830811850c2043081043081081043081081)) else (if j < 27 then 0x4121918308114b0c20410812486461851852c3081042043 else (if j < 28 then 0x420430811852c61590c20430810c20430811830812cf0c2 else 0xc204570d1850c20490c204b4c60c20486430811853c3081))) else (if j < 32 then (if j < 30 then 0x810c20430812081830811850c20410810420430812485d1 else (if j < 31 then 0x430812cb1861492080c2041185449203081046161185683 else 0xc20482c30810452030810c20460c20420410810c205a0c2)) else (if j < 33 then 0x2060c20461430810420411854430810c204f3c308184b5c6 else (if j < 34 then 0x24614308118308114b0c20410810c204118554b2c3081048 else 0x1482461430811830810c204205e2d91852c92170c204614f)))) else (if j < 41 then (if j < 38 then (if j < 36 then 0x810810c204308124308108104521e1850c20490c2042041 else (if j < 37 then 0x1830810c20420430810430812cf18614921c0c204114b183 else 0xc20430810c20461460c20430810810c20410810c2049185)) else (if j < 39 then 0x1461481830810810c20490c20461460c204308108168614d else (if j < 40 then 0xc20410c20420460c20486430811852d12cf0c204920b246 else 0x8144308118534f5c308104b2c90c2048206148186143081))) else (if j < 44 then (if j < 42 then 0x430810c20510c20420412cf0c204920f78308114b443081 else (if j < 43 then 0x1830812080c20411850c20430810420460c2043081081042 else 0x1650c20410810c20412d918308120f0c204614f243081081)) else (if j < 45 then 0x1461481830810810c20460c20430810812482090c2046146 else (if j < 46 then 0x492060c20461430812430810c20430811850c20490c2046 else 0x810482112481861491850c20410c204308108184f2c90c2)))))) else (if j < 70 then (if j < 58 then (if j < 52 then (if j < 49 then (if j < 48 then 0x430817861430812430810811853c90c20420460c204b2c3 else 0x34f2c30810492030812461611851830810c204204614f0c2) else (if j < 50 then 0xc20420430811852c30810420612cb446149208443081185 else (if j < 51 then 0x4108104920614b4461430819830810812430810c20453c6 else 0x420430810c20430810482d12cb1852092080c20461850c2))) else (if j < 55 then (if j < 53 then 0x18544b5c30810482c30810452210c20420491850c20410c2 else (if j < 54 then 0x8114b34920308178615a1852430810c20461492080c2041 else 0xc20511850c20490c2048206185186143081042041081683)) else (if j < 56 then 0x2cb0c20492080c20411850c20430810430810810453c3081 else (if j < 57 then 0x430810c20460c20430810810c205144f1830813cf0c2041 else 0x1830810810c20461854430810810484c90c20452c61480c2)))) else (if j < 64 then (if j < 61 then (if j < 59 then 0x8104308120b1856461480c20430810c20460c2046143081 else (if j < 60 then 0x812480c20411854461460c20430810813492060c2046143 else 0x4461430816830810812482c60c204520308104205144b183)) else (if j < 62 then 0x1851852110c20420611850c20410c20420410c204204614b else (if j < 63 then 0x430810430810c204204145924308144b1853e12480c2051 else 0x461490c204308114f1861430810c20412081852061850c2))) else (if j < 67 then (if j < 65 then 0x818461460c20430810810456492080c20461850c2043081 else (if j < 66 then 0x410c205164308168b2c614f2482030811861461480c2041 else 0x4920308104614308104308164b0c20412480c20411850c2)) else (if j < 68 then 0x44f0c20412cf0c204920b4492061484461430814430810c2 else (if j < 69 then 0x811854430810c20461492251830811570c2043081183081 else 0x2461490c20430810c20420430811861515cb0c2041248443))))) else (if j < 82 then (if j < 76 then (if j < 73 then (if j < 71 then 0x1851861460c20420410810c20613cb1830812480c2041185 else (if j < 72 then 0x430810c20490c20453c61480c204308144b2c3081048209 else 0xc20430810c20410c20420411532487030811856461480c2)) else (if j < 74 then 0x810c20411854512da0c20492110c20461490c2043081148 else (if j < 75 then 0x8108104204d2481852e31850c20490c204614614b183081 else 0x2482da2cf18520920b0c2046148843081081246143081043))) else (if j < 79 then (if j < 77 then 0xc20452030810c20612488430811853430810c204b643081 else (if j < 78 then 0x461852430810810452030810c20460c20430810810482c6 else 0x482110c20461512480c20411850c20410c20420430810c2)) else (if j < 80 then 0x810c20430810461460c20430810811853d11850c205a0c2 else (if j < 81 then 0x510c204205a1853430810c20483c920b1856461480c2043 else 0x1830810810420461606892030812461430811830811850c2)))) else (if j < 88 then (if j < 85 then (if j < 83 then 0xc20430811858461430810430812cb783081208246146185 else (if j < 84 then 0x2de1851852110c204205e3cb1830812480c2055185683081 else 0xc20461480c20410810c205a0c20430810c2043081248248)) else (if j < 86 then 0x1851861510c20420410c204820614f1861430810c2041081 else (if j < 87 then 0x430812485c91851852c60c20420430810461510c2042041 else 0xc204d2486992c91854492060c20461430811830810810c2))) else (if j < 91 then (if j < 89 then 0x810c20492081830811850c20410810420430810453d13cb else (if j < 90 then 0x1430810c20410814461491854430810c2046143081183081 else 0x2430810c20430811850c204d0c204204920f248206165186)) else (if j < 92 then 0x810461430810430810810c20410c20420461480c2043081 else (if j < 93 then 0x4d10c20452d10c204204d1854461490c2043081185349203 else 0x61610c204308120b6915c614884b3c3081248)))))))

private def ib (i : ℕ) := (ibWord (i/32) >>> (6*(i%32))) % 64

private def valid (n : ℕ) : Bool :=
  decide (n ≤ 2 ∨ 3000 < n ∨ (ia n < 39 ∧ ib n < 39 ∧ practicalValue (ib n) = practicalValue (ia n) + 2 ∧
    practicalValue (ia n) < 2 * n - 1 ∧ smallTest (2 * n - 1 - practicalValue (ia n)) = true))

private def rowsBlock (j : ℕ) := (List.range 50).all (fun i => valid (50*j+i))

private theorem rows_0 : rowsBlock 0 = true := by decide +kernel
private theorem rows_1 : rowsBlock 1 = true := by decide +kernel
private theorem rows_2 : rowsBlock 2 = true := by decide +kernel
private theorem rows_3 : rowsBlock 3 = true := by decide +kernel
private theorem rows_4 : rowsBlock 4 = true := by decide +kernel
private theorem rows_5 : rowsBlock 5 = true := by decide +kernel
private theorem rows_6 : rowsBlock 6 = true := by decide +kernel
private theorem rows_7 : rowsBlock 7 = true := by decide +kernel
private theorem rows_8 : rowsBlock 8 = true := by decide +kernel
private theorem rows_9 : rowsBlock 9 = true := by decide +kernel
private theorem rows_10 : rowsBlock 10 = true := by decide +kernel
private theorem rows_11 : rowsBlock 11 = true := by decide +kernel
private theorem rows_12 : rowsBlock 12 = true := by decide +kernel
private theorem rows_13 : rowsBlock 13 = true := by decide +kernel
private theorem rows_14 : rowsBlock 14 = true := by decide +kernel
private theorem rows_15 : rowsBlock 15 = true := by decide +kernel
private theorem rows_16 : rowsBlock 16 = true := by decide +kernel
private theorem rows_17 : rowsBlock 17 = true := by decide +kernel
private theorem rows_18 : rowsBlock 18 = true := by decide +kernel
private theorem rows_19 : rowsBlock 19 = true := by decide +kernel
private theorem rows_20 : rowsBlock 20 = true := by decide +kernel
private theorem rows_21 : rowsBlock 21 = true := by decide +kernel
private theorem rows_22 : rowsBlock 22 = true := by decide +kernel
private theorem rows_23 : rowsBlock 23 = true := by decide +kernel
private theorem rows_24 : rowsBlock 24 = true := by decide +kernel
private theorem rows_25 : rowsBlock 25 = true := by decide +kernel
private theorem rows_26 : rowsBlock 26 = true := by decide +kernel
private theorem rows_27 : rowsBlock 27 = true := by decide +kernel
private theorem rows_28 : rowsBlock 28 = true := by decide +kernel
private theorem rows_29 : rowsBlock 29 = true := by decide +kernel
private theorem rows_30 : rowsBlock 30 = true := by decide +kernel
private theorem rows_31 : rowsBlock 31 = true := by decide +kernel
private theorem rows_32 : rowsBlock 32 = true := by decide +kernel
private theorem rows_33 : rowsBlock 33 = true := by decide +kernel
private theorem rows_34 : rowsBlock 34 = true := by decide +kernel
private theorem rows_35 : rowsBlock 35 = true := by decide +kernel
private theorem rows_36 : rowsBlock 36 = true := by decide +kernel
private theorem rows_37 : rowsBlock 37 = true := by decide +kernel
private theorem rows_38 : rowsBlock 38 = true := by decide +kernel
private theorem rows_39 : rowsBlock 39 = true := by decide +kernel
private theorem rows_40 : rowsBlock 40 = true := by decide +kernel
private theorem rows_41 : rowsBlock 41 = true := by decide +kernel
private theorem rows_42 : rowsBlock 42 = true := by decide +kernel
private theorem rows_43 : rowsBlock 43 = true := by decide +kernel
private theorem rows_44 : rowsBlock 44 = true := by decide +kernel
private theorem rows_45 : rowsBlock 45 = true := by decide +kernel
private theorem rows_46 : rowsBlock 46 = true := by decide +kernel
private theorem rows_47 : rowsBlock 47 = true := by decide +kernel
private theorem rows_48 : rowsBlock 48 = true := by decide +kernel
private theorem rows_49 : rowsBlock 49 = true := by decide +kernel
private theorem rows_50 : rowsBlock 50 = true := by decide +kernel
private theorem rows_51 : rowsBlock 51 = true := by decide +kernel
private theorem rows_52 : rowsBlock 52 = true := by decide +kernel
private theorem rows_53 : rowsBlock 53 = true := by decide +kernel
private theorem rows_54 : rowsBlock 54 = true := by decide +kernel
private theorem rows_55 : rowsBlock 55 = true := by decide +kernel
private theorem rows_56 : rowsBlock 56 = true := by decide +kernel
private theorem rows_57 : rowsBlock 57 = true := by decide +kernel
private theorem rows_58 : rowsBlock 58 = true := by decide +kernel
private theorem rows_59 : rowsBlock 59 = true := by decide +kernel
private theorem rows_60 : rowsBlock 60 = true := by decide +kernel

private theorem rowsBlocks (j : Fin 61) : rowsBlock j.val = true := by
  fin_cases j
  · exact rows_0
  · exact rows_1
  · exact rows_2
  · exact rows_3
  · exact rows_4
  · exact rows_5
  · exact rows_6
  · exact rows_7
  · exact rows_8
  · exact rows_9
  · exact rows_10
  · exact rows_11
  · exact rows_12
  · exact rows_13
  · exact rows_14
  · exact rows_15
  · exact rows_16
  · exact rows_17
  · exact rows_18
  · exact rows_19
  · exact rows_20
  · exact rows_21
  · exact rows_22
  · exact rows_23
  · exact rows_24
  · exact rows_25
  · exact rows_26
  · exact rows_27
  · exact rows_28
  · exact rows_29
  · exact rows_30
  · exact rows_31
  · exact rows_32
  · exact rows_33
  · exact rows_34
  · exact rows_35
  · exact rows_36
  · exact rows_37
  · exact rows_38
  · exact rows_39
  · exact rows_40
  · exact rows_41
  · exact rows_42
  · exact rows_43
  · exact rows_44
  · exact rows_45
  · exact rows_46
  · exact rows_47
  · exact rows_48
  · exact rows_49
  · exact rows_50
  · exact rows_51
  · exact rows_52
  · exact rows_53
  · exact rows_54
  · exact rows_55
  · exact rows_56
  · exact rows_57
  · exact rows_58
  · exact rows_59
  · exact rows_60

private theorem rowsAt (i : ℕ) (hi : i < 3050) : valid i = true := by
  have h := List.all_eq_true.mp (rowsBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change valid (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem isPrac {m : ℕ} (h : Practical m) : IsPractical m := by
  refine ⟨h.1, fun k hk => ?_⟩
  rw [ArithmeticFunction.sigma_one_apply] at hk
  obtain ⟨s, hs, he⟩ := h.2 k hk
  exact ⟨s, hs, he⟩

theorem OMA.solution : OMA.R_oeis_a208243_R1.H1 := by
  intro n h1 h2
  have hv := of_decide_eq_true (rowsAt n (by omega))
  rcases hv with h | h | ⟨ha, hb, hab, hlt, hp⟩
  · omega
  · omega
  refine ⟨2 * n - 1 - practicalValue (ia n), practicalValue (ia n), smallSound hp,
    isPrac (practicalAt ⟨ia n, ha⟩), ?_, by omega⟩
  rw [← hab]
  exact isPrac (practicalAt ⟨ib n, hb⟩)
