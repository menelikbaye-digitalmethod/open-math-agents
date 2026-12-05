import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

/-!
# OeisA4290.conjecture.R1.H1.R1.H3.R1.H4.R1.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace DecimalComplementProduct

private def repunit (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

private theorem repunit_eq (k : ℕ) : 9 * repunit k + 1 = 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 9 * (Nat.ofDigits 10 (List.replicate (k+1) 1)) + 1 = _
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    change 9 * (1 + 10 * repunit k) + 1 = 10^k * 10
    omega

private theorem complement_sum (l : List ℕ) (bits : ∀ d ∈ l, d ≤ 1) :
    Nat.ofDigits 10 l + Nat.ofDigits 10 (l.map (fun d => 1-d)) = repunit l.length := by
  induction l with
  | nil => rfl
  | cons d tail ih =>
    have hd : d ≤ 1 := bits d (by simp)
    have ht : ∀ x ∈ tail, x ≤ 1 := fun x hx => bits x (by simp [hx])
    have sum := ih ht
    unfold repunit at ⊢
    simp only [List.map_cons, List.length_cons, List.replicate_succ, Nat.ofDigits_cons]
    change d + 10 * Nat.ofDigits 10 tail + (1 - d + 10 * Nat.ofDigits 10 (tail.map (fun d => 1-d))) =
      1 + 10 * repunit tail.length
    omega

private theorem ofDigits_binary (l : List ℕ) (bits : ∀ d ∈ l, d ≤ 1) :
    ∀ d ∈ Nat.digits 10 (Nat.ofDigits 10 l), d = 0 ∨ d = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro d hd
    have hx : x ≤ 1 := bits x (by simp)
    have hxs : ∀ t ∈ xs, t ≤ 1 := fun t ht => bits t (by simp [ht])
    rw [Nat.ofDigits_cons] at hd
    by_cases hzero : x + 10 * Nat.ofDigits 10 xs = 0
    · simp [hzero] at hd
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hzero)] at hd
      have hm : (x + 10 * Nat.ofDigits 10 xs) % 10 = x := by omega
      have hv : (x + 10 * Nat.ofDigits 10 xs) / 10 = Nat.ofDigits 10 xs := by omega
      rw [hm,hv] at hd
      rcases List.mem_cons.mp hd with rfl | ht
      · omega
      · exact ih hxs d ht

theorem witness (l : List ℕ) (bits : ∀ d ∈ l, d ≤ 1)
    (positive : 0 < Nat.ofDigits 10 l) :
    let k := l.length
    let n := 10^k - 9 * Nat.ofDigits 10 l
    0 < n ∧ n < 10^k - 1 ∧
      ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ m < 10^(2*k) ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  let k := l.length
  let b := Nat.ofDigits 10 l
  let n := 10^k - 9*b
  let c := l.map (fun d => 1-d)
  let m := Nat.ofDigits 10 (l ++ c)
  change 0 < n ∧ n < 10^k - 1 ∧
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ m < 10^(2*k) ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1
  have hsum : b + Nat.ofDigits 10 c = repunit k := complement_sum l bits
  have hrep := repunit_eq k
  have hn : 0 < n := by dsimp [n]; omega
  have hstrict : n < 10^k - 1 := by dsimp [n]; change 0 < b at positive; omega
  have hm : m = repunit k * n := by
    have hnat : n + 9*b = 10^k := by dsimp [n]; omega
    have hm' : m = b + 10^k * Nat.ofDigits 10 c := by
      change Nat.ofDigits 10 (l ++ c) = _
      rw [Nat.ofDigits_append]
    apply Nat.add_right_cancel (m := 9*b*repunit k)
    calc
      m + 9*b*repunit k =
          10^k * Nat.ofDigits 10 c + b*(9*repunit k+1) := by rw [hm']; ring
      _ = 10^k * (b + Nat.ofDigits 10 c) := by rw [hrep]; ring
      _ = 10^k * repunit k := by rw [hsum]
      _ = repunit k * n + 9*b*repunit k := by rw [← hnat]; ring
  have hb : ∀ d ∈ l ++ c, d ≤ 1 := by
    intro d hd
    rcases List.mem_append.mp hd with hx | hx
    · exact bits d hx
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      omega
  have hlen : (l ++ c).length = 2*k := by simp [k, c]; omega
  refine ⟨hn, hstrict, m, ?_, ?_, ?_, ofDigits_binary _ hb⟩
  · rw [hm]
    exact Nat.mul_pos (by change 0 < b at positive; omega) hn
  · rw [hm]
    exact dvd_mul_left n _
  · rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length (by decide) (fun d hd => by have := hb d hd; omega)

theorem below_record (l : List ℕ) (bits : ∀ d ∈ l, d ≤ 1)
    (positive : 0 < Nat.ofDigits 10 l) :
    ∃ m < (10^(9*l.length)-1)/9, 0 < m ∧
      (10^l.length - 9 * Nat.ofDigits 10 l) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  obtain ⟨_, _, m, hm, hdvd, hlt, hbits⟩ := witness l bits positive
  have hlen : 0 < l.length := by
    by_contra he
    have lempty : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [lempty] at positive
  have hpow : 10^(2*l.length) ≤ (10^(9*l.length)-1)/9 := by
    rw [← Nat.geomSum_eq (m := 10) (by decide)]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (10^j)) (Finset.mem_range.mpr (by omega))
  exact ⟨m, hlt.trans_le hpow, hm, hdvd, hbits⟩

def firstMask (l : List (Fin 3)) : ℕ := Nat.ofDigits 10 (l.map (fun d => if d = 0 then 0 else 1))

def secondMask (l : List (Fin 3)) : ℕ := Nat.ofDigits 10 (l.map (fun d => if d = 2 then 1 else 0))

private theorem maskedBlocks (l : List (Fin 3)) :
    let low := l.map (fun d => if d = 2 then 0 else 1)
    let middle := l.map (fun d => if d = 1 then 0 else 1)
    Nat.ofDigits 10 low + secondMask l = repunit l.length ∧
      Nat.ofDigits 10 middle + firstMask l = repunit l.length + secondMask l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons d tail ih =>
    rcases ih with ⟨low, middle⟩
    fin_cases d <;>
      simp [firstMask, secondMask, repunit, List.replicate_succ, Nat.ofDigits_cons] at low middle ⊢ <;> omega

theorem witness_three_blocks_masks (l : List (Fin 3)) (nonempty : 0 < l.length) :
    let h := l.length
    let n := 10^h * (1 + 9 * firstMask l) + (1 + 9 * secondMask l)
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ m < 10^(3*h) ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  let h := l.length
  let p := firstMask l
  let b := secondMask l
  let low := l.map (fun d => if d = 2 then 0 else 1)
  let middle := l.map (fun d => if d = 1 then 0 else 1)
  let high := l.map (fun d => if d = 0 then 0 else 1)
  let n := 10^h * (1 + 9*p) + (1 + 9*b)
  let m := Nat.ofDigits 10 (low ++ middle ++ high)
  change ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ m < 10^(3*h) ∧
    ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1
  have hp : Nat.ofDigits 10 high = p := rfl
  have hlenLow : low.length = h := by simp [low,h]
  have hlenMiddle : middle.length = h := by simp [middle,h]
  have hlenHigh : high.length = h := by simp [high,h]
  have hlenPair : (low ++ middle).length = h+h := by simp [hlenLow,hlenMiddle]
  have hlen : (low ++ middle ++ high).length = 3*h := by simp [hlenHigh]; omega
  obtain ⟨hlow, hmiddle⟩ := maskedBlocks l
  change Nat.ofDigits 10 low + b = repunit h at hlow
  change Nat.ofDigits 10 middle + p = repunit h + b at hmiddle
  have hrep := repunit_eq h
  have hpos : 0 < repunit h := by
    have hp : (10 : ℕ)^1 ≤ 10^h := Nat.pow_le_pow_right (by decide) nonempty
    omega
  have heval : m = Nat.ofDigits 10 low + 10^h * Nat.ofDigits 10 middle + (10^h)^2 * p := by
    change Nat.ofDigits 10 ((low ++ middle) ++ high) = _
    rw [Nat.ofDigits_append, Nat.ofDigits_append, hlenPair, hlenLow, pow_add, pow_two, hp]
  have hm : m = repunit h * n := by
    apply Nat.add_right_cancel (m := 10^h*p+b)
    calc
      m + (10^h*p+b) =
          (Nat.ofDigits 10 low + b) + 10^h*(Nat.ofDigits 10 middle+p) + (10^h)^2*p := by
            rw [heval]
            ring
      _ = repunit h + 10^h*(repunit h+b) + (10^h)^2*p := by rw [hlow, hmiddle]
      _ = repunit h*n + (10^h*p+b) := by
        dsimp [n]
        have h1 : 10^h*b = (9*repunit h+1)*b := by rw [hrep]
        have h2 : (10^h)^2*p = 10^h*(9*repunit h+1)*p := by rw [hrep]; ring
        rw [show 10^h*(repunit h+b) = 10^h*repunit h+10^h*b by ring, h1, h2]
        ring
  have hb : ∀ d ∈ low ++ middle ++ high, d ≤ 1 := by
    intro d hd
    rcases List.mem_append.mp hd with hpair | hhigh
    · rcases List.mem_append.mp hpair with hlow | hmid
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hlow
        split <;> decide
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hmid
        split <;> decide
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hhigh
      split <;> decide
  refine ⟨m, ?_, ?_, ?_, ofDigits_binary _ hb⟩
  · rw [hm]
    exact Nat.mul_pos hpos (by dsimp [n]; omega)
  · rw [hm]
    exact dvd_mul_left n _
  · rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length (by decide) (fun d hd => by have := hb d hd; omega)

theorem below_record_three_blocks_masks (l : List (Fin 3)) (nonempty : 0 < l.length)
    (not_full : 1 + 9 * firstMask l < 10^l.length) :
    let h := l.length
    let n := 10^h * (1 + 9 * firstMask l) + (1 + 9 * secondMask l)
    0 < n ∧ n < 10^(2*h)-1 ∧
      ∃ m < (10^(9*(2*h))-1)/9, 0 < m ∧ n ∣ m ∧
        ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  let h := l.length
  let p := firstMask l
  let b := secondMask l
  let n := 10^h * (1+9*p)+(1+9*b)
  change 0 < n ∧ n < 10^(2*h)-1 ∧ _
  change 1 + 9*p < 10^h at not_full
  obtain ⟨m, hm, hdvd, hlt, hbits⟩ := witness_three_blocks_masks l nonempty
  have hp : (10 : ℕ)^1 ≤ 10^h := Nat.pow_le_pow_right (by decide) nonempty
  have hrep := repunit_eq h
  have hb : b ≤ repunit h := by
    have hlow := (maskedBlocks l).1
    change Nat.ofDigits 10 (l.map (fun d => if d = 2 then 0 else 1)) + b = repunit h at hlow
    omega
  have hq : 1+9*b ≤ 10^h := by omega
  have hc : (1+9*p)+2 ≤ 10^h := by omega
  have hbound := Nat.mul_le_mul_left (10^h) hc
  rw [Nat.mul_add, Nat.mul_comm _ 2] at hbound
  have hstrict : n < 10^(2*h)-1 := by
    rw [Nat.mul_comm 2 h, pow_mul, pow_two]
    dsimp [n]
    omega
  have hmax : 10^(3*h) ≤ (10^(9*(2*h))-1)/9 := by
    rw [← Nat.geomSum_eq (m := 10) (by decide)]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (10^j)) (Finset.mem_range.mpr (by omega))
  exact ⟨by dsimp [n]; omega, hstrict, m, hlt.trans_le hmax, hm, hdvd, hbits⟩

end DecimalComplementProduct

theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H2 := by
  refine ⟨DecimalComplementProduct.below_record, ?_⟩
  intro l len a b room
  exact (DecimalComplementProduct.below_record_three_blocks_masks l len room).2.2
