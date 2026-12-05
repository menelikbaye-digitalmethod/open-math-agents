import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1
import Mathlib

/-! If the only repeated odd prime is 19, the ordinary-prime successor restrictions
 exclude eight further 2-adic heights of the exponent of 19 and additional odd
 divisors at the surviving heights below 46. Uses the fast modular check from
 Denyven’s repeated-19 reduction (PR #73274). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1_H2_R1

theorem zmod_pow_foldl {m b : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (b : ZMod m) ^ e = (acc : ZMod m) →
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) :
        ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * (b % m) % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem check_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p)^e = 1 := by
  simpa using zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr

private theorem check_power_ne_one {p g e : ℕ} (width : ℕ) {r : ℕ}
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = r) (hn : r % p ≠ 1 % p) : (g : ZMod p)^e ≠ 1 := by
  rw [zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr]
  exact zmod_ne_one hn

private def powerWidth (e : ℕ) : ℕ := e.log2 + 1

private abbrev represents (e : ℕ) : Prop :=
  (bitsOf e (powerWidth e)).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e

private theorem lucas_table (n g : ℕ) (rows : List (ℕ × ℕ))
    (hfull : represents (n-1) ∧ modCheck n g (n-1) (powerWidth (n-1)) = 1)
    (hfac : (rows.map (fun r => r.1 ^ r.2)).prod = n-1)
    (hrows : ∀ r ∈ rows,
      let e := (n-1)/r.1
      represents e ∧ modCheck n g e (powerWidth e) % n ≠ 1 % n)
    (hprime : ∀ q ∈ rows.map Prod.fst, q.Prime) : n.Prime := by
  apply lucas_primality n (g : ZMod n)
  · exact check_power_one (powerWidth (n-1)) hfull.1 hfull.2
  · intro p hp hd
    rw [←hfac] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp hx
    have hqPrime := hprime q (List.mem_map.mpr ⟨(q,k),hq,rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpx)
    subst p
    have htest := hrows (q,k) hq
    exact check_power_ne_one (powerWidth ((n-1)/q)) htest.1 rfl htest.2







private theorem prime_2371 : Nat.Prime 2371 := by
  refine lucas_table 2371 2 [(2,1), (3,1), (5,1), (79,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_table 167772161 3 [(2,25), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_469762049 : Nat.Prime 469762049 := by
  refine lucas_table 469762049 3 [(2,26), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_46723 : Nat.Prime 46723 := by
  refine lucas_table 46723 2 [(2,1), (3,1), (13,1), (599,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1632314729 : Nat.Prime 1632314729 := by
  refine lucas_table 1632314729 3 [(2,3), (11,1), (397,1), (46723,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_46723

private theorem prime_2885681153 : Nat.Prime 2885681153 := by
  refine lucas_table 2885681153 3 [(2,26), (43,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_3489660929 : Nat.Prime 3489660929 := by
  refine lucas_table 3489660929 3 [(2,28), (13,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_8858370049 : Nat.Prime 8858370049 := by
  refine lucas_table 8858370049 23 [(2,28), (3,1), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12348030977 : Nat.Prime 12348030977 := by
  refine lucas_table 12348030977 5 [(2,29), (23,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_52613349377 : Nat.Prime 52613349377 := by
  refine lucas_table 52613349377 3 [(2,30), (7,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_75161927681 : Nat.Prime 75161927681 := by
  refine lucas_table 75161927681 3 [(2,31), (5,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_80329310209 : Nat.Prime 80329310209 := by
  refine lucas_table 80329310209 13 [(2,26), (3,2), (7,1), (19,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_108984795137 : Nat.Prime 108984795137 := by
  refine lucas_table 108984795137 3 [(2,29), (7,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_110595407873 : Nat.Prime 110595407873 := by
  refine lucas_table 110595407873 3 [(2,30), (103,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_236223201281 : Nat.Prime 236223201281 := by
  refine lucas_table 236223201281 3 [(2,32), (5,1), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_584652423169 : Nat.Prime 584652423169 := by
  refine lucas_table 584652423169 14 [(2,29), (3,2), (11,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_768530710529 : Nat.Prime 768530710529 := by
  refine lucas_table 768530710529 3 [(2,28), (7,1), (409,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1460288880641 : Nat.Prime 1460288880641 := by
  refine lucas_table 1460288880641 3 [(2,34), (5,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1743756722177 : Nat.Prime 1743756722177 := by
  refine lucas_table 1743756722177 3 [(2,33), (7,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_table 2748779069441 3 [(2,39), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_3556232921089 : Nat.Prime 3556232921089 := by
  refine lucas_table 3556232921089 22 [(2,34), (3,2), (23,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4064649674753 : Nat.Prime 4064649674753 := by
  refine lucas_table 4064649674753 3 [(2,29), (67,1), (113,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10479720202241 : Nat.Prime 10479720202241 := by
  refine lucas_table 10479720202241 3 [(2,35), (5,1), (61,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10869488484353 : Nat.Prime 10869488484353 := by
  refine lucas_table 10869488484353 3 [(2,30), (53,1), (191,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_44530220924929 : Nat.Prime 44530220924929 := by
  refine lucas_table 44530220924929 7 [(2,39), (3,4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_83700322664449 : Nat.Prime 83700322664449 := by
  refine lucas_table 83700322664449 11 [(2,37), (3,1), (7,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_96757023244289 : Nat.Prime 96757023244289 := by
  refine lucas_table 96757023244289 3 [(2,43), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_124253403873281 : Nat.Prime 124253403873281 := by
  refine lucas_table 124253403873281 3 [(2,33), (5,1), (11,1), (263,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_188291366256641 : Nat.Prime 188291366256641 := by
  refine lucas_table 188291366256641 3 [(2,38), (5,1), (137,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_203959406952449 : Nat.Prime 203959406952449 := by
  refine lucas_table 203959406952449 3 [(2,39), (7,1), (53,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_215504279044097 : Nat.Prime 215504279044097 := by
  refine lucas_table 215504279044097 3 [(2,42), (7,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_341398360424449 : Nat.Prime 341398360424449 := by
  refine lucas_table 341398360424449 7 [(2,39), (3,3), (23,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_489832430174209 : Nat.Prime 489832430174209 := by
  refine lucas_table 489832430174209 7 [(2,39), (3,4), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1231453023109121 : Nat.Prime 1231453023109121 := by
  refine lucas_table 1231453023109121 3 [(2,45), (5,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1527084212027393 : Nat.Prime 1527084212027393 := by
  refine lucas_table 1527084212027393 3 [(2,37), (41,1), (271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3091002063585281 : Nat.Prime 3091002063585281 := by
  refine lucas_table 3091002063585281 6 [(2,38), (5,1), (13,1), (173,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7881299347898369 : Nat.Prime 7881299347898369 := by
  refine lucas_table 7881299347898369 6 [(2,50), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_9147936743096321 : Nat.Prime 9147936743096321 := by
  refine lucas_table 9147936743096321 3 [(2,47), (5,1), (13,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_13378857486778369 : Nat.Prime 13378857486778369 := by
  refine lucas_table 13378857486778369 14 [(2,43), (3,2), (13,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_13752691440222209 : Nat.Prime 13752691440222209 := by
  refine lucas_table 13752691440222209 6 [(2,42), (53,1), (59,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_17169973579350017 : Nat.Prime 17169973579350017 := by
  refine lucas_table 17169973579350017 3 [(2,48), (61,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_31525197391593473 : Nat.Prime 31525197391593473 := by
  refine lucas_table 31525197391593473 3 [(2,52), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_261560622108377089 : Nat.Prime 261560622108377089 := by
  refine lucas_table 261560622108377089 23 [(2,46), (3,2), (7,1), (59,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_305224427870617601 : Nat.Prime 305224427870617601 := by
  refine lucas_table 305224427870617601 3 [(2,45), (5,2), (347,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_19185334412598312961 : Nat.Prime 19185334412598312961 := by
  refine lucas_table 19185334412598312961 13 [(2,54), (3,1), (5,1), (71,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_461168601842738790401 : Nat.Prime 461168601842738790401 := by
  refine lucas_table 461168601842738790401 3 [(2,64), (5,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_3761 : Nat.Prime 3761 := by
  refine lucas_table 3761 3 [(2,4), (5,1), (47,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_542017222353293934593 : Nat.Prime 542017222353293934593 := by
  refine lucas_table 542017222353293934593 3 [(2,57), (3761,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_3761

set_option maxRecDepth 8192 in
private theorem prime_94742477562572257099777 : Nat.Prime 94742477562572257099777 := by
  refine lucas_table 94742477562572257099777 5 [(2,68), (3,1), (107,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_283591020017173791768577 : Nat.Prime 283591020017173791768577 := by
  refine lucas_table 283591020017173791768577 5 [(2,63), (3,1), (37,1), (277,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_4533471823554859405148161 : Nat.Prime 4533471823554859405148161 := by
  refine lucas_table 4533471823554859405148161 11 [(2,78), (3,1), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

theorem component_dvd {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have ht : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

theorem lift_odd_dvd {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

private theorem twice_dvd {a d : ℕ} (hd : 0<d) (ha : d∣a) (no : a%(2*d)≠d) : 2*d∣a := by
  obtain ⟨t,rfl⟩ := ha
  rcases Nat.even_or_odd t with ⟨b,bb⟩|⟨b,bb⟩
  · exact ⟨b,by rw [bb]; ring⟩
  · have eq : d*t=(2*d)*b+d := by rw [bb]; ring
    have less : d<2*d := by omega
    exact (no (by rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt less])).elim

private theorem combined_residue {e k d : ℕ} (high : e % (2*2^k)=2^k)
    (odd : Odd d) (div : d∣e) : e % (2*(2^k*d))=2^k*d := by
  let t := 2^k
  have tpos : 0<t := by dsimp [t]; positivity
  have dpos : 0<d := by obtain ⟨u,hu⟩ := odd; omega
  obtain ⟨v,hv⟩ : ∃ v,e=t*(2*v+1) := ⟨e/(2*t),by
    have hh := Nat.div_add_mod e (2*t)
    change e%(2*t)=t at high
    rw [high] at hh
    linarith [hh]⟩
  obtain ⟨w,hw⟩ := ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left (hv ▸ div)
  rcases Nat.even_or_odd w with ⟨u,hu⟩ | ⟨u,hu⟩
  · have heven : 2*v+1=2*(d*u) := by rw [hw,hu]; ring
    omega
  · have eq : e=(2*(t*d))*u+t*d := by rw [hv,hw,hu]; ring
    have more : t*d<2*(t*d) := by have := Nat.mul_pos tpos dpos; omega
    change e % (2*(t*d))=t*d
    rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt more]

private def ordinaryPrimes (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))

private theorem ordinary_mem {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (q2 : q ≠ 2) (q19 : q ≠ 19) (div : q ∣ n) :
    q ∈ ordinaryPrimes n := by
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨q2, Nat.mem_primeFactors.mpr ⟨qp, div, hn.2.ne'⟩⟩,
      by simpa using q19⟩

private structure Sources (e : ℕ) (ordinary : Finset ℕ) : Prop where
  seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 19 → q ∣ 19 ^ e + 1 → q ∈ ordinary
  next : ∀ {p}, p ∈ ordinary → ∀ q, q.Prime → q ≠ 2 → q ≠ 19 → q ∣ p + 1 → q ∈ ordinary

private theorem sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) :
    Sources (n.factorization 19) (ordinaryPrimes n) := by
  obtain ⟨d19, simple⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' unique
  refine ⟨?_, ?_⟩
  · intro q qp q2 q19 div
    exact ordinary_mem hn qp q2 q19 (component_dvd hn (by decide) d19 qp q2 div)
  · intro p pm q qp q2 q19 div
    obtain ⟨pm, same⟩ := Finset.mem_filter.mp pm
    obtain ⟨p2, pm⟩ := Finset.mem_erase.mp pm
    have p19 : p ≠ 19 := by simpa using same
    have step : q ∣ p ^ n.factorization p + 1 := by
      rw [simple p pm p2 p19, pow_one]
      exact div
    exact ordinary_mem hn qp q2 q19
      (component_dvd hn (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm) qp q2 step)

private def lowHeights : List ℕ := [24, 25, 27, 28, 29, 31, 33, 36, 37, 38, 41, 42, 45]

private def pureHeights : List ℕ := [48, 50, 53, 56, 62, 63, 67, 72]

private def oddDivisors : ℕ → List ℕ
  | 24 => [3, 5, 7]
  | 25 => [29, 33, 43]
  | 27 => [7, 13, 23]
  | 28 => [3, 35, 67]
  | 29 => [49, 53, 103]
  | 31 => [5, 11, 29]
  | 33 => [23, 61, 85]
  | 36 => [5, 41, 87]
  | 37 => [13, 27, 53]
  | 38 => [5, 69, 81]
  | 41 => [35, 49, 59]
  | 42 => [9, 11, 25]
  | 45 => [5, 59, 61]
  | _ => []

private theorem exclude_odd {e : ℕ} {ordinary : Finset ℕ} (s : Sources e ordinary)
    (noFive : ∀ p ∈ ordinary, ¬5 ∣ p + 1)
    (noThree : ∀ p ∈ ordinary, 3 ∣ p + 1 → p = 5)
    {k : ℕ} (km : k ∈ lowHeights) (hk : e % (2 * 2 ^ k) = 2 ^ k) :
    ∀ d ∈ oddDivisors k, ¬d ∣ e := by
  obtain ⟨seed, next⟩ := s
  simp only [lowHeights, List.mem_cons, List.not_mem_nil, or_false] at km
  rcases km with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 3) hd
      have a0 : 80329310209 ∈ ordinary := seed 80329310209 prime_80329310209
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 24 3 80329310209 (by decide +kernel)))
      exact noFive 80329310209 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 5) hd
      have a0 : 167772161 ∈ ordinary := seed 167772161 prime_167772161
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 24 5 167772161 (by decide +kernel)))
      exact (by decide : 167772161 ≠ 5) (noThree 167772161 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 7) hd
      have a0 : 469762049 ∈ ordinary := seed 469762049 prime_469762049
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 24 7 469762049 (by decide +kernel)))
      exact (by decide : 469762049 ≠ 5) (noThree 469762049 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 29) hd
      have a0 : 108984795137 ∈ ordinary := seed 108984795137 prime_108984795137
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 25 29 108984795137 (by decide +kernel)))
      exact (by decide : 108984795137 ≠ 5) (noThree 108984795137 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 33) hd
      have a0 : 8858370049 ∈ ordinary := seed 8858370049 prime_8858370049
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 25 33 8858370049 (by decide +kernel)))
      exact noFive 8858370049 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 43) hd
      have a0 : 2885681153 ∈ ordinary := seed 2885681153 prime_2885681153
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 25 43 2885681153 (by decide +kernel)))
      exact (by decide : 2885681153 ≠ 5) (noThree 2885681153 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 7) hd
      have a0 : 768530710529 ∈ ordinary := seed 768530710529 prime_768530710529
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 27 7 768530710529 (by decide +kernel)))
      exact (by decide : 768530710529 ≠ 5) (noThree 768530710529 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 13) hd
      have a0 : 3489660929 ∈ ordinary := seed 3489660929 prime_3489660929
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 27 13 3489660929 (by decide +kernel)))
      exact (by decide : 3489660929 ≠ 5) (noThree 3489660929 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 23) hd
      have a0 : 12348030977 ∈ ordinary := seed 12348030977 prime_12348030977
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 27 23 12348030977 (by decide +kernel)))
      exact (by decide : 12348030977 ≠ 5) (noThree 12348030977 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 3) hd
      have a0 : 584652423169 ∈ ordinary := seed 584652423169 prime_584652423169
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 28 3 584652423169 (by decide +kernel)))
      exact noFive 584652423169 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 35) hd
      have a0 : 75161927681 ∈ ordinary := seed 75161927681 prime_75161927681
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 28 35 75161927681 (by decide +kernel)))
      exact (by decide : 75161927681 ≠ 5) (noThree 75161927681 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 67) hd
      have a0 : 4064649674753 ∈ ordinary := seed 4064649674753 prime_4064649674753
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 28 67 4064649674753 (by decide +kernel)))
      exact (by decide : 4064649674753 ≠ 5) (noThree 4064649674753 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 49) hd
      have a0 : 52613349377 ∈ ordinary := seed 52613349377 prime_52613349377
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 29 49 52613349377 (by decide +kernel)))
      exact (by decide : 52613349377 ≠ 5) (noThree 52613349377 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 53) hd
      have a0 : 10869488484353 ∈ ordinary := seed 10869488484353 prime_10869488484353
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 29 53 10869488484353 (by decide +kernel)))
      exact (by decide : 10869488484353 ≠ 5) (noThree 10869488484353 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 103) hd
      have a0 : 110595407873 ∈ ordinary := seed 110595407873 prime_110595407873
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 29 103 110595407873 (by decide +kernel)))
      exact (by decide : 110595407873 ≠ 5) (noThree 110595407873 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 5) hd
      have a0 : 124253403873281 ∈ ordinary := seed 124253403873281 prime_124253403873281
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 31 5 124253403873281 (by decide +kernel)))
      exact (by decide : 124253403873281 ≠ 5) (noThree 124253403873281 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 11) hd
      have a0 : 236223201281 ∈ ordinary := seed 236223201281 prime_236223201281
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 31 11 236223201281 (by decide +kernel)))
      exact (by decide : 236223201281 ≠ 5) (noThree 236223201281 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 29) hd
      have a0 : 1743756722177 ∈ ordinary := seed 1743756722177 prime_1743756722177
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 31 29 1743756722177 (by decide +kernel)))
      exact (by decide : 1743756722177 ≠ 5) (noThree 1743756722177 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 23) hd
      have a0 : 3556232921089 ∈ ordinary := seed 3556232921089 prime_3556232921089
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 33 23 3556232921089 (by decide +kernel)))
      exact noFive 3556232921089 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 61) hd
      have a0 : 10479720202241 ∈ ordinary := seed 10479720202241 prime_10479720202241
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 33 61 10479720202241 (by decide +kernel)))
      exact (by decide : 10479720202241 ≠ 5) (noThree 10479720202241 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 85) hd
      have a0 : 1460288880641 ∈ ordinary := seed 1460288880641 prime_1460288880641
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 33 85 1460288880641 (by decide +kernel)))
      exact (by decide : 1460288880641 ≠ 5) (noThree 1460288880641 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 5) hd
      have a0 : 188291366256641 ∈ ordinary := seed 188291366256641 prime_188291366256641
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 36 5 188291366256641 (by decide +kernel)))
      exact (by decide : 188291366256641 ≠ 5) (noThree 188291366256641 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 41) hd
      have a0 : 1527084212027393 ∈ ordinary := seed 1527084212027393 prime_1527084212027393
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 36 41 1527084212027393 (by decide +kernel)))
      exact (by decide : 1527084212027393 ≠ 5) (noThree 1527084212027393 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 87) hd
      have a0 : 83700322664449 ∈ ordinary := seed 83700322664449 prime_83700322664449
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 36 87 83700322664449 (by decide +kernel)))
      exact noFive 83700322664449 a0 (by decide)
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 13) hd
      have a0 : 3091002063585281 ∈ ordinary := seed 3091002063585281 prime_3091002063585281
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 37 13 3091002063585281 (by decide +kernel)))
      exact (by decide : 3091002063585281 ≠ 5) (noThree 3091002063585281 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 27) hd
      have a0 : 489832430174209 ∈ ordinary := seed 489832430174209 prime_489832430174209
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 37 27 489832430174209 (by decide +kernel)))
      exact noFive 489832430174209 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 53) hd
      have a0 : 203959406952449 ∈ ordinary := seed 203959406952449 prime_203959406952449
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 37 53 203959406952449 (by decide +kernel)))
      exact (by decide : 203959406952449 ≠ 5) (noThree 203959406952449 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 5) hd
      have a0 : 2748779069441 ∈ ordinary := seed 2748779069441 prime_2748779069441
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 38 5 2748779069441 (by decide +kernel)))
      exact (by decide : 2748779069441 ≠ 5) (noThree 2748779069441 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 69) hd
      have a0 : 341398360424449 ∈ ordinary := seed 341398360424449 prime_341398360424449
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 38 69 341398360424449 (by decide +kernel)))
      exact noFive 341398360424449 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 81) hd
      have a0 : 44530220924929 ∈ ordinary := seed 44530220924929 prime_44530220924929
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 38 81 44530220924929 (by decide +kernel)))
      exact noFive 44530220924929 a0 (by decide)
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 35) hd
      have a0 : 1231453023109121 ∈ ordinary := seed 1231453023109121 prime_1231453023109121
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 41 35 1231453023109121 (by decide +kernel)))
      exact (by decide : 1231453023109121 ≠ 5) (noThree 1231453023109121 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 49) hd
      have a0 : 215504279044097 ∈ ordinary := seed 215504279044097 prime_215504279044097
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 41 49 215504279044097 (by decide +kernel)))
      exact (by decide : 215504279044097 ≠ 5) (noThree 215504279044097 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 59) hd
      have a0 : 13752691440222209 ∈ ordinary := seed 13752691440222209 prime_13752691440222209
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 41 59 13752691440222209 (by decide +kernel)))
      exact (by decide : 13752691440222209 ≠ 5) (noThree 13752691440222209 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 9) hd
      have a0 : 13378857486778369 ∈ ordinary := seed 13378857486778369 prime_13378857486778369
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 42 9 13378857486778369 (by decide +kernel)))
      exact noFive 13378857486778369 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 11) hd
      have a0 : 96757023244289 ∈ ordinary := seed 96757023244289 prime_96757023244289
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 42 11 96757023244289 (by decide +kernel)))
      exact (by decide : 96757023244289 ≠ 5) (noThree 96757023244289 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 25) hd
      have a0 : 305224427870617601 ∈ ordinary := seed 305224427870617601 prime_305224427870617601
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 42 25 305224427870617601 (by decide +kernel)))
      exact (by decide : 305224427870617601 ≠ 5) (noThree 305224427870617601 a0 (by decide))
  · intro d dm hd
    simp only [oddDivisors, List.mem_cons, List.not_mem_nil, or_false] at dm
    rcases dm with rfl | rfl | rfl
    · have hr := combined_residue hk (by decide : Odd 5) hd
      have a0 : 9147936743096321 ∈ ordinary := seed 9147936743096321 prime_9147936743096321
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 45 5 9147936743096321 (by decide +kernel)))
      exact (by decide : 9147936743096321 ≠ 5) (noThree 9147936743096321 a0 (by decide))
    · have hr := combined_residue hk (by decide : Odd 59) hd
      have a0 : 261560622108377089 ∈ ordinary := seed 261560622108377089 prime_261560622108377089
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 45 59 261560622108377089 (by decide +kernel)))
      exact noFive 261560622108377089 a0 (by decide)
    · have hr := combined_residue hk (by decide : Odd 61) hd
      have a0 : 17169973579350017 ∈ ordinary := seed 17169973579350017 prime_17169973579350017
        (by decide) (by decide) (lift_odd_dvd hr
          (Supplier19Cert.divides_odd_power 45 61 17169973579350017 (by decide +kernel)))
      exact (by decide : 17169973579350017 ≠ 5) (noThree 17169973579350017 a0 (by decide))

set_option maxRecDepth 8192 in
private theorem exclude_pure {e : ℕ} {ordinary : Finset ℕ} (s : Sources e ordinary)
    (noThree : ∀ p ∈ ordinary, 3 ∣ p + 1 → p = 5)
    {k : ℕ} (km : k ∈ pureHeights) : e % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro hk
  obtain ⟨seed, next⟩ := s
  simp only [pureHeights, List.mem_cons, List.not_mem_nil, or_false] at km
  rcases km with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr : e % (2 * (2 ^ 48 * 1)) = 2 ^ 48 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 7881299347898369 ∈ ordinary := seed 7881299347898369 prime_7881299347898369
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 48 1 7881299347898369 (by decide +kernel)))
    exact (by decide : 7881299347898369 ≠ 5) (noThree 7881299347898369 a0 (by decide))
  · have hr : e % (2 * (2 ^ 50 * 1)) = 2 ^ 50 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 31525197391593473 ∈ ordinary := seed 31525197391593473 prime_31525197391593473
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 50 1 31525197391593473 (by decide +kernel)))
    exact (by decide : 31525197391593473 ≠ 5) (noThree 31525197391593473 a0 (by decide))
  · have hr : e % (2 * (2 ^ 53 * 1)) = 2 ^ 53 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 19185334412598312961 ∈ ordinary := seed 19185334412598312961 prime_19185334412598312961
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 53 1 19185334412598312961 (by decide +kernel)))
    have a1 : 1632314729 ∈ ordinary :=
      next a0 1632314729 prime_1632314729 (by decide) (by decide) (by decide)
    exact (by decide : 1632314729 ≠ 5) (noThree 1632314729 a1 (by decide))
  · have hr : e % (2 * (2 ^ 56 * 1)) = 2 ^ 56 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 542017222353293934593 ∈ ordinary := seed 542017222353293934593 prime_542017222353293934593
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 56 1 542017222353293934593 (by decide +kernel)))
    exact (by decide : 542017222353293934593 ≠ 5) (noThree 542017222353293934593 a0 (by decide))
  · have hr : e % (2 * (2 ^ 62 * 1)) = 2 ^ 62 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 283591020017173791768577 ∈ ordinary := seed 283591020017173791768577 prime_283591020017173791768577
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 62 1 283591020017173791768577 (by decide +kernel)))
    have a1 : 2371 ∈ ordinary :=
      next a0 2371 prime_2371 (by decide) (by decide) (by decide)
    have a2 : 593 ∈ ordinary :=
      next a1 593 (by norm_num) (by decide) (by decide) (by decide)
    exact (by decide : 593 ≠ 5) (noThree 593 a2 (by decide))
  · have hr : e % (2 * (2 ^ 63 * 1)) = 2 ^ 63 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 461168601842738790401 ∈ ordinary := seed 461168601842738790401 prime_461168601842738790401
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 63 1 461168601842738790401 (by decide +kernel)))
    exact (by decide : 461168601842738790401 ≠ 5) (noThree 461168601842738790401 a0 (by decide))
  · have hr : e % (2 * (2 ^ 67 * 1)) = 2 ^ 67 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 94742477562572257099777 ∈ ordinary := seed 94742477562572257099777 prime_94742477562572257099777
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 67 1 94742477562572257099777 (by decide +kernel)))
    have a1 : 743 ∈ ordinary :=
      next a0 743 (by norm_num) (by decide) (by decide) (by decide)
    exact (by decide : 743 ≠ 5) (noThree 743 a1 (by decide))
  · have hr : e % (2 * (2 ^ 72 * 1)) = 2 ^ 72 * 1 := by
      simpa only [mul_one] using hk
    have a0 : 4533471823554859405148161 ∈ ordinary := seed 4533471823554859405148161 prime_4533471823554859405148161
      (by decide) (by decide) (lift_odd_dvd hr
        (Supplier19Cert.divides_odd_power 72 1 4533471823554859405148161 (by decide +kernel)))
    have a1 : 131 ∈ ordinary :=
      next a0 131 (by norm_num) (by decide) (by decide) (by decide)
    exact (by decide : 131 ≠ 5) (noThree 131 a1 (by decide))

private theorem bands (e : ℕ) (start : 2 ^ 24 ∣ e)
    (excluded : ∀ k ∈ ([26, 30, 32, 34, 35, 39, 40, 43, 44] : List ℕ), e % (2 * 2 ^ k) ≠ 2 ^ k) :
    (∃ k ∈ lowHeights, e % (2 * 2 ^ k) = 2 ^ k) ∨ 2 ^ 46 ∣ e := by
  by_cases low : ∃ k ∈ lowHeights, e % (2 * 2 ^ k) = 2 ^ k
  · exact Or.inl low
  · refine Or.inr ?_
    have lift : ∀ t ≤ 22, 2 ^ (24 + t) ∣ e := by
      intro t
      induction t with
      | zero => intro _; exact start
      | succ t ih =>
        intro bound
        have mem : 24 + t ∈ List.range' 24 22 := by
          exact List.mem_range'.mpr ⟨t, by omega, by simp⟩
        have cover : ∀ k ∈ List.range' 24 22, k ∈ lowHeights ∨
            k ∈ ([26, 30, 32, 34, 35, 39, 40, 43, 44] : List ℕ) := by decide +kernel
        have no : e % (2 * 2 ^ (24 + t)) ≠ 2 ^ (24 + t) := by
          rcases cover _ mem with hm | hm
          · exact fun he => low ⟨24 + t, hm, he⟩
          · exact excluded _ hm
        have next := twice_dvd (show 0 < 2 ^ (24 + t) by positivity) (ih (by omega)) no
        simpa only [Nat.add_succ, pow_succ, mul_comm (2 : ℕ)] using next
    exact lift 22 (by decide)

/-- Below height 46, only the listed heights can occur and each has specified
forbidden divisors of the odd part of the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
     3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5)) →
    ∀ k ∈ ([24, 25, 27, 28, 29, 31, 33, 36, 37, 38, 41, 42, 45] : List ℕ), n.factorization 19 % (2 * 2 ^ k) = 2 ^ k →
    (∀ d ∈ (match k with
        | 24 => [3, 5, 7]
        | 25 => [29, 33, 43]
        | 27 => [7, 13, 23]
        | 28 => [3, 35, 67]
        | 29 => [49, 53, 103]
        | 31 => [5, 11, 29]
        | 33 => [23, 61, 85]
        | 36 => [5, 41, 87]
        | 37 => [13, 27, 53]
        | 38 => [5, 69, 81]
        | 41 => [35, 49, 59]
        | 42 => [9, 11, 25]
        | 45 => [5, 59, 61]
        | _ => []), ¬d ∣ n.factorization 19) →
    padicValNat 2 n ≤ A

/-- The remaining high branch has an exponent divisible by 2^46, with
eight additional heights excluded by explicit ordinary-prime paths. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
     3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5)) →
    2 ^ 46 ∣ n.factorization 19 →
    (∀ k ∈ ([48, 50, 53, 56, 62, 63, 67, 72] : List ℕ), n.factorization 19 % (2 * 2 ^ k) ≠ 2 ^ k) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1.H2 := by
  rintro ⟨A, a⟩ ⟨B, b⟩
  refine ⟨max A B, ?_⟩
  intro n hn unique h32 h20 h28 h4 hp start old
  have s := sources hn unique
  have noFive : ∀ p ∈ ordinaryPrimes n, ¬5 ∣ p + 1 := hp.2.2.1
  have noThree : ∀ p ∈ ordinaryPrimes n, 3 ∣ p + 1 → p = 5 := hp.2.2.2
  rcases bands (n.factorization 19) start old with ⟨k, km, hk⟩ | high
  · exact (a n hn unique h32 h20 h28 h4 hp k km hk
      (exclude_odd s noFive noThree km hk)).trans (le_max_left A B)
  · exact (b n hn unique h32 h20 h28 h4 hp high
      (fun k km => exclude_pure s noThree km)).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1_H2_R1
