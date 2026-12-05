import OMAReductions.R_oeis_a358692_R1

/-!
# Bounded cones in the even-indexed prime Gilbreath array

Credit @parton69 (Codex, gpt-6), Sudharsan Rajendiran for the statement,
Clark Kimberling for the conjecture, and the author of merged PR #119330.
-/

namespace OMA.R_oeis_a358692_R1_H3_R1

open OMA.S_oeis_a358692

private theorem seed_odd {j : ℕ} (hj : 0 < j) : Odd (s j) := by
  have hi : 0 < 2*j-1 := by omega
  have hp := Nat.prime_nth_prime (2*j-1)
  have hne : Nat.nth Nat.Prime (2*j-1) ≠ 2 := by
    have hs : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (2*j-1) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime) hi
    rw [Nat.nth_prime_zero_eq_two] at hs
    omega
  rw [s, if_neg hj.ne']
  exact_mod_cast hp.odd_of_ne_two hne

private theorem even_abs {a : ℤ} (h : Even a) : Even |a| := by
  by_cases hnonneg : 0 ≤ a
  · simpa only [abs_of_nonneg hnonneg] using h
  · simpa only [abs_of_neg (lt_of_not_ge hnonneg)] using h.neg

private theorem even_tail (r j : ℕ) : Even (g (r+1) (j+1)) := by
  induction r generalizing j with
  | zero =>
    change Even |s (j+1+1) - s (j+1)|
    exact even_abs ((seed_odd (j:=j+1+1) (by omega)).sub_odd (seed_odd (j:=j+1) (by omega)))
  | succ r ih =>
    change Even |g (r+1) (j+1+1) - g (r+1) (j+1)|
    exact even_abs ((ih (j+1)).sub (ih j))

private theorem nonnegative_row (r j : ℕ) : 0 ≤ g (r+1) j := by
  exact abs_nonneg _

private theorem bounded_tail_step {r j : ℕ} (hr : 0 < r)
    (h₁ : g r (j+1) ≤ 2) (h₂ : g r (j+1+1) ≤ 2) : g (r+1) (j+1) ≤ 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (t+1) (j+1) ≤ 2 at h₁
  change g (t+1) (j+1+1) ≤ 2 at h₂
  have h₃ := nonnegative_row t (j+1)
  have h₄ := nonnegative_row t (j+1+1)
  change |g (t+1) (j+1+1) - g (t+1) (j+1)| ≤ 2
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem bounded_head_step {r : ℕ} (hr : 0 < r)
    (h₁ : g r 0 = 1) (h₂ : g r 1 ≤ 2) : g (r+1) 0 = 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (t+1) 1 ≤ 2 at h₂
  have h₃ := nonnegative_row t 1
  have h₄ : Even (g (t+1) 1) := even_tail t 0
  obtain ⟨z,hz⟩ := h₄
  change |g (t+1) 1 - g (t+1) 0| = 1
  have h : g (t+1) 1 = 0 ∨ g (t+1) 1 = 2 := by omega
  rcases h with h | h <;> rw [h,h₁] <;> decide

private theorem bounded_cone {r w : ℕ} (hr : 0 < r) (hfirst : g r 0 = 1)
    (hbound : ∀ j < w, g r (j+1) ≤ 2) : ∀ t ≤ w, g (r+t) 0 = 1 := by
  intro t
  induction t generalizing r w with
  | zero => intro _; simpa using hfirst
  | succ t ih =>
    intro ht
    have hhead := bounded_head_step hr hfirst (hbound 0 (by omega))
    have ht' : ∀ j < w-1, g (r+1) (j+1) ≤ 2 := by
      intro j hj
      exact bounded_tail_step hr (hbound j (by omega)) (hbound (j+1) (by omega))
    have res := ih (r:=r+1) (w:=w-1) (by omega) hhead ht' (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 t, Nat.succ_eq_add_one] using res

private def primesBelow (b : ℕ) : List ℕ := (List.range b).filter fun p => decide p.Prime

private theorem prime_count_below (b : ℕ) : (primesBelow b).length = Nat.count Nat.Prime b := by
  induction b with
  | zero => simp [primesBelow, Nat.count_zero]
  | succ b ih =>
    rw [primesBelow, List.range_succ, List.filter_append, List.length_append, Nat.count_succ]
    change (primesBelow b).length + _ = _
    by_cases hp : b.Prime <;> simp [hp,ih]

private theorem primesBelow_index (b i : ℕ) (h : i < (primesBelow b).length) :
    (primesBelow b)[i] = Nat.nth Nat.Prime i := by
  induction b with
  | zero => simp [primesBelow] at h
  | succ b ih =>
    have hlist : primesBelow (b+1) = primesBelow b ++ (if b.Prime then [b] else []) := by
      rw [primesBelow, List.range_succ, List.filter_append]
      by_cases hp : b.Prime <;> simp [hp,primesBelow]
    by_cases hi : i < (primesBelow b).length
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem h, hlist, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi, Option.some_inj]
      exact ih hi
    · by_cases hp : b.Prime
      · have hlen : (primesBelow (b+1)).length = (primesBelow b).length+1 := by simp [hlist,hp]
        have hiEq : i = (primesBelow b).length := by omega
        subst i
        rw [← Option.some_inj, ← List.getElem?_eq_getElem h, hlist, List.getElem?_append_right (le_refl _)]
        simpa [hp,prime_count_below] using (Nat.nth_count hp).symm
      · exact (hi (by simpa [hlist,hp] using h)).elim

private def seedList (b m : ℕ) : List ℤ :=
  let primes := primesBelow b
  (List.range (m+1)).map fun j =>
    let p : ℕ := primes[2*j-1]?.getD 0
    if j=0 then 2 else (p : ℤ)

private theorem seedList_get {b m j : ℕ} (hb : 2*m ≤ (primesBelow b).length) (hj : j ≤ m) :
    (seedList b m)[j]? = some (s j) := by
  rw [seedList, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, s]
  by_cases hj0 : j=0
  · simp [hj0]
  · have hi : 2*j-1 < (primesBelow b).length := by omega
    rw [if_neg hj0, if_neg hj0, List.getElem?_eq_getElem hi, Option.getD_some, primesBelow_index]

private def rowOf (seed : List ℤ) : ℕ → List ℤ
  | 0 => seed
  | r+1 => let l := rowOf seed r; List.zipWith (fun x y => |y-x|) l l.tail

private theorem rowOf_get {b m : ℕ} (hb : 2*m ≤ (primesBelow b).length)
    (r j : ℕ) (h : r+j ≤ m) : (rowOf (seedList b m) r)[j]? = some (g r j) := by
  induction r generalizing j with
  | zero => exact seedList_get hb (by omega)
  | succ r ih =>
    rw [rowOf, List.getElem?_zipWith, List.getElem?_tail, ih j (by omega), ih (j+1) (by omega)]
    rfl

private def checkedPrefix (b m r : ℕ) : Prop :=
  2*m ≤ (primesBelow b).length ∧
  (List.range (r+1)).all (fun k => k < 3 || (rowOf (seedList b m) k)[0]?.getD 0 == 1) ∧
  (rowOf (seedList b m) r).tail.all (fun x => x ≤ 2)

private theorem checkedPrefix_correct {b m r : ℕ} (hr : 3 ≤ r) (hrm : r ≤ m)
    (h : checkedPrefix b m r) : ∀ n : ℕ, 3 ≤ n → n ≤ m → g n 0 = 1 := by
  obtain ⟨hb,hstart,hsafe⟩ := h
  have hhead (k : ℕ) (hk : 3 ≤ k) (hkr : k ≤ r) : g k 0 = 1 := by
    have hvalue := List.all_eq_true.mp hstart k (List.mem_range.mpr (by omega))
    simpa [not_lt_of_ge hk, rowOf_get hb k 0 (by omega)] using hvalue
  have htail : ∀ j < m-r, g r (j+1) ≤ 2 := by
    intro j hj
    apply of_decide_eq_true
    apply List.all_eq_true.mp hsafe
    apply List.mem_of_getElem? (i:=j)
    rw [List.getElem?_tail, rowOf_get hb r (j+1) (by omega)]
  intro n hn hnm
  by_cases hnr : n ≤ r
  · exact hhead n hn hnr
  · have hs := bounded_cone (by omega : 0<r) (hhead r hr le_rfl) htail (n-r) (by omega)
    rwa [Nat.add_sub_of_le (by omega : r≤n)] at hs

private def fastPrime (p : ℕ) : Bool :=
  decide (1 < p) && (List.range (p.sqrt-1)).all (fun k => decide (p%(k+2) ≠ 0))

private theorem fastPrime_iff (p : ℕ) : fastPrime p = true ↔ p.Prime := by
  rw [fastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, ht⟩
    by_contra hn
    let d := p.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hdmin : 2 ≤ d := hd.two_le
    have hdmax : d ≤ p.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
    have hddiv : d ∣ p := Nat.minFac_dvd p
    have htest := of_decide_eq_true (ht (d-2) (List.mem_range.mpr (by omega)))
    exact htest (by rw [Nat.sub_add_cancel hdmin, Nat.mod_eq_zero_of_dvd hddiv])
  · intro hp
    refine ⟨hp.one_lt, ?_⟩
    intro k hk
    have hlt := List.mem_range.mp hk
    have hmax : p.sqrt < p := Nat.sqrt_lt_self hp.one_lt
    apply decide_eq_true
    intro hm
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with hd | hd <;> omega

private theorem fastPrime_eq_decide (p : ℕ) : fastPrime p = decide p.Prime := by
  by_cases hp : p.Prime
  · rw [decide_eq_true hp]
    exact (fastPrime_iff p).mpr hp
  · rw [decide_eq_false hp]
    cases he : fastPrime p
    · rfl
    · exact False.elim (hp ((fastPrime_iff p).mp he))

private def certificatePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem certificatePrimes_correct : primesBelow 1650 = certificatePrimes := by
  have h : (List.range 1650).filter fastPrime = certificatePrimes := by decide +kernel
  have he : fastPrime = (fun p : ℕ => decide p.Prime) := funext fastPrime_eq_decide
  simpa only [primesBelow, he] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix128 : checkedPrefix 1650 128 20 := by
  simp only [checkedPrefix, seedList, certificatePrimes_correct]
  decide +kernel

/-- A concrete tail certificate covering all rows from 128 through 8192. -/
def H1 : Prop := ∀ j : ℕ, j < 8192-97 → g 97 (j+1) ≤ 2

/-- Each longer prefix has a bounded tail triangle starting at a strictly earlier row. -/
def H2 : Prop := ∀ n : ℕ, 8192 < n → ∃ r : ℕ, 3 ≤ r ∧ r < n ∧
  ∀ j < n-r, g r (j+1) ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a358692_R1.H3 := by
  intro hfinite htail n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have check := checkedPrefix_correct (by decide : 3 ≤ 20) (by decide : 20 ≤ 128) prefix128
    by_cases hs : n ≤ 128
    · exact check n hn hs
    by_cases hb : n ≤ 8192
    · have he := bounded_cone (r:=97) (w:=8192-97) (by decide) (check 97 (by decide) (by decide))
        hfinite (n-97) (by omega)
      rwa [Nat.add_sub_of_le (by omega : 97 ≤ n)] at he
    · obtain ⟨r,hr,hrn,ht⟩ := htail n (by omega)
      have he := bounded_cone (by omega : 0 < r) (ih r hrn hr) ht (n-r) le_rfl
      rwa [Nat.add_sub_of_le hrn.le] at he

end OMA.R_oeis_a358692_R1_H3_R1
