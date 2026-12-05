import OMAStatements.S_oeis_a339991

namespace OMA.R_oeis_a339991_R2

open OMA.S_oeis_a339991

def H1 : Prop :=
  let allowed := fun prime : ℕ => prime.Prime ∧ Odd prime ∧
    ∀ exponent : ℕ, prime ≠ 2 ^ (exponent + 1) - 1 ∧ prime ≠ 2 ^ exponent + 1
  let edge := fun prime next : ℕ => ∃ width : ℕ, next = (prime ^ 2 - 1) / 2 ^ width ∧
    ∀ bit < width, ¬ (((prime ^ 2 - 1) / 2 ^ bit).Prime ∧ Odd ((prime ^ 2 - 1) / 2 ^ bit))
  ∀ length : ℕ, 0 < length → ∀ path : ℕ → ℕ,
    (∀ index < length, allowed (path index) ∧ edge (path index) (path (index + 1))) → path length ≠ path 0

def H2 : Prop :=
  let allowed := fun prime : ℕ => prime.Prime ∧ Odd prime ∧
    ∀ exponent : ℕ, prime ≠ 2 ^ (exponent + 1) - 1 ∧ prime ≠ 2 ^ exponent + 1
  let edge := fun prime next : ℕ => ∃ width : ℕ, next = (prime ^ 2 - 1) / 2 ^ width ∧
    ∀ bit < width, ¬ (((prime ^ 2 - 1) / 2 ^ bit).Prime ∧ Odd ((prime ^ 2 - 1) / 2 ^ bit))
  ∀ path : ℕ → ℕ, (∀ index, allowed (path index) ∧ edge (path index) (path (index + 1))) →
    ∃ bound : ℕ, ∀ index, path index ≤ bound

theorem join_hits {start middle steps : ℕ} (first : f^[steps] start = middle)
    (second : ∃ time : ℕ, f^[time] middle = 1) : ∃ time : ℕ, f^[time] start = 1 := by
  obtain ⟨time, finish⟩ := second
  exact ⟨time + steps, by rw [Function.iterate_add_apply, first, finish]⟩

theorem doubled (value : ℕ) : f (2 * value) = value := by
  have even : Even (2 * value) := ⟨value, by omega⟩
  rw [f, if_pos even]; omega

theorem strip_twos (exponent value : ℕ) : f^[exponent] (2 ^ exponent * value) = value := by
  induction exponent with
  | zero => simp
  | succ exponent induction =>
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc, doubled, induction]

theorem odd_prime (value : ℕ) (odd : Odd value) (prime : value.Prime) : f value = value ^ 2 - 1 := by
  rw [f, if_neg (Nat.not_even_iff_odd.mpr odd), if_pos prime]

theorem odd_composite (value : ℕ) (odd : Odd value) (composite : ¬ value.Prime) : f value = value - 1 := by
  rw [f, if_neg (Nat.not_even_iff_odd.mpr odd), if_neg composite]

theorem plus_family (exponent : ℕ) : ∃ time : ℕ, f^[time] (2 ^ exponent + 1) = 1 := by
  induction exponent with
  | zero => exact ⟨1, by decide⟩
  | succ exponent induction =>
    let half := 2 ^ exponent
    rw [pow_succ']
    change ∃ time : ℕ, f^[time] (2 * half + 1) = 1
    have odd : Odd (2 * half + 1) := ⟨half, rfl⟩
    by_cases prime : (2 * half + 1).Prime
    · have square : (2 * half + 1) ^ 2 - 1 = 2 ^ (exponent + 2) * (half + 1) := by
        have raw : (2 * half + 1) ^ 2 = (4 * half) * (half + 1) + 1 := by ring
        have power : 2 ^ (exponent + 2) = 4 * half := by dsimp [half]; rw [pow_add]; ring
        rw [raw, power]; omega
      apply join_hits (middle := half + 1) (steps := exponent + 2 + 1) _ induction
      rw [Function.iterate_succ_apply, odd_prime _ odd prime, square, strip_twos]
    · refine ⟨exponent + 1 + 1, ?_⟩
      rw [Function.iterate_succ_apply, odd_composite _ odd prime]
      have value : 2 * half + 1 - 1 = 2 ^ (exponent + 1) * 1 := by dsimp [half]; rw [pow_succ']; omega
      rw [value, strip_twos]

theorem minus_family (exponent : ℕ) : ∃ time : ℕ, f^[time] (2 ^ (exponent + 1) - 1) = 1 := by
  induction exponent with
  | zero => exact ⟨0, by decide⟩
  | succ exponent induction =>
    let half := 2 ^ (exponent + 1)
    let prior := half - 1
    have positive : 0 < half := by dsimp [half]; positivity
    have predEq : half = prior + 1 := by dsimp [prior]; omega
    have form : 2 ^ (exponent.succ + 1) - 1 = 2 * prior + 1 := by
      rw [pow_succ']; change 2 * half - 1 = _; omega
    rw [form]
    have odd : Odd (2 * prior + 1) := ⟨prior, rfl⟩
    by_cases prime : (2 * prior + 1).Prime
    · have square : (2 * prior + 1) ^ 2 - 1 = 2 ^ (exponent + 3) * prior := by
        have raw : (2 * prior + 1) ^ 2 = (4 * (prior + 1)) * prior + 1 := by ring
        have power : 2 ^ (exponent + 3) = 4 * half := by
          change 2 ^ ((exponent + 1) + 2) = _; rw [pow_add]; dsimp [half]; ring
        rw [raw, power, predEq]; omega
      apply join_hits (middle := prior) (steps := exponent + 3 + 1) _ induction
      rw [Function.iterate_succ_apply, odd_prime _ odd prime, square, strip_twos]
    · apply join_hits (middle := prior) (steps := 2) _ induction
      change f (f (2 * prior + 1)) = prior
      rw [odd_composite _ odd prime, show 2 * prior + 1 - 1 = 2 * prior by omega, doubled]

theorem halve_prefix (value : ℕ) (large : 1 < value) (skip : ¬ (value.Prime ∧ Odd value)) :
    ∃ steps : ℕ, 0 < steps ∧ f^[steps] value = value / 2 := by
  by_cases even : Even value
  · exact ⟨1, by decide, by rw [Function.iterate_one, f, if_pos even]⟩
  have odd := Nat.not_even_iff_odd.mp even
  have composite : ¬ value.Prime := fun prime => skip ⟨prime, odd⟩
  have remainder := Nat.odd_iff.mp odd
  refine ⟨2, by decide, ?_⟩
  change f (f value) = value / 2
  rw [odd_composite _ odd composite, show value - 1 = 2 * (value / 2) by omega, doubled]

theorem first_prefix (value : ℕ) (positive : 0 < value) : ∃ width time : ℕ,
    (value / 2 ^ width = 1 ∨ (value / 2 ^ width).Prime ∧ Odd (value / 2 ^ width)) ∧
    (∀ bit < width, ¬ ((value / 2 ^ bit).Prime ∧ Odd (value / 2 ^ bit))) ∧
    f^[time] value = value / 2 ^ width := by
  induction value using Nat.strong_induction_on with
  | _ value induction =>
    by_cases stop : value = 1 ∨ value.Prime ∧ Odd value
    · exact ⟨0, 0, by simpa using stop, by simp, by simp⟩
    have nonone : value ≠ 1 := fun one => stop (.inl one)
    have composite : ¬ (value.Prime ∧ Odd value) := fun pair => stop (.inr pair)
    obtain ⟨steps, _, hop⟩ := halve_prefix value (by omega) composite
    obtain ⟨width, time, terminal, skips, hit⟩ := induction (value / 2) (by omega) (by omega)
    have shift (bit : ℕ) : value / 2 ^ (bit + 1) = (value / 2) / 2 ^ bit := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    refine ⟨width + 1, time + steps, by simpa only [shift] using terminal, ?_, ?_⟩
    · intro bit bound
      cases bit with
      | zero => simpa using composite
      | succ bit => rw [shift]; exact skips bit (by omega)
    · rw [Function.iterate_add_apply, hop, hit, shift]

theorem follow_prefix (value width : ℕ) (large : 1 < value / 2 ^ width)
    (skips : ∀ bit < width, ¬ ((value / 2 ^ bit).Prime ∧ Odd (value / 2 ^ bit))) :
    ∃ time : ℕ, f^[time] value = value / 2 ^ width := by
  induction width generalizing value with
  | zero => exact ⟨0, by simp⟩
  | succ width induction =>
    have shift (bit : ℕ) : value / 2 ^ (bit + 1) = (value / 2) / 2 ^ bit := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have lower := Nat.div_le_self value (2 ^ (width + 1))
    have skipped : ¬ (value.Prime ∧ Odd value) := by simpa using skips 0 (by omega)
    obtain ⟨steps, _, hop⟩ := halve_prefix value (by omega) skipped
    have tail (bit : ℕ) (bound : bit < width) : ¬ (((value / 2) / 2 ^ bit).Prime ∧ Odd ((value / 2) / 2 ^ bit)) := by
      simpa only [shift] using skips (bit + 1) (by omega)
    obtain ⟨time, hit⟩ := induction (value / 2) (by simpa only [shift] using large) tail
    exact ⟨time + steps, by rw [Function.iterate_add_apply, hop, hit, shift]⟩

theorem edge_realizes {source target : ℕ} (prime : source.Prime) (odd : Odd source) (high : 1 < target)
    (edge : ∃ width : ℕ, target = (source ^ 2 - 1) / 2 ^ width ∧
      ∀ bit < width, ¬ (((source ^ 2 - 1) / 2 ^ bit).Prime ∧ Odd ((source ^ 2 - 1) / 2 ^ bit))) :
    ∃ time : ℕ, 0 < time ∧ f^[time] source = target := by
  obtain ⟨width, rfl, skips⟩ := edge
  obtain ⟨time, hit⟩ := follow_prefix _ width high skips
  exact ⟨time + 1, by omega, by rw [Function.iterate_succ_apply, odd_prime _ odd prime, hit]⟩

theorem increasing_edge : (73 : ℕ).Prime ∧ Odd (73 : ℕ) ∧ (83 : ℕ).Prime ∧ Odd (83 : ℕ) ∧
    73 < (83 : ℕ) ∧ 83 = (73 ^ 2 - 1 : ℕ) / 2 ^ 6 ∧
    ∀ bit : ℕ, bit < 6 → ¬ (((73 ^ 2 - 1 : ℕ) / 2 ^ bit).Prime ∧ Odd ((73 ^ 2 - 1 : ℕ) / 2 ^ bit)) := by
  refine ⟨by decide, ⟨36, rfl⟩, by decide, ⟨41, rfl⟩, by decide, by decide, ?_⟩
  intro bit bound
  interval_cases bit <;> norm_num

theorem finite_walk (path : ℕ → ℕ) (length : ℕ)
    (chain : ∀ index < length, ∃ time : ℕ, 0 < time ∧ f^[time] (path index) = path (index + 1)) :
    ∃ duration : ℕ, length ≤ duration ∧ f^[duration] (path 0) = path length := by
  induction length with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ length induction =>
    obtain ⟨duration, lower, hit⟩ := induction (fun index bound => chain index (by omega))
    obtain ⟨time, positive, hop⟩ := chain length (by omega)
    exact ⟨time + duration, by omega, by rw [Function.iterate_add_apply, hit, hop]⟩

theorem stays_below_one {start time later : ℕ} (hit : f^[time] start = 1) (afterHit : time ≤ later) : f^[later] start ≤ 1 := by
  have tail (steps : ℕ) : f^[steps] 1 ≤ 1 := by
    induction steps with
    | zero => simp
    | succ steps induction =>
      rw [Function.iterate_succ_apply']
      rcases show f^[steps] 1 = 0 ∨ f^[steps] 1 = 1 by omega with atZero | atOne
      · rw [atZero]; decide
      · rw [atOne]; decide
  rw [show later = (later - time) + time by omega, Function.iterate_add_apply, hit]
  exact tail _

theorem necessary (solved : type_of% @OMA.S_oeis_a339991.main) : H1 ∧ H2 := by
  constructor
  · intro length positive path chain closed
    have seed := (chain 0 positive).1.1
    have primeAt (index : ℕ) (bound : index ≤ length) : (path index).Prime := by
      by_cases last : index = length
      · rw [last, closed]; exact seed
      · exact (chain index (by omega)).1.1
    have hops (index : ℕ) (bound : index < length) :=
      edge_realizes (chain index bound).1.1 (chain index bound).1.2.1 (primeAt (index + 1) (by omega)).one_lt (chain index bound).2
    obtain ⟨duration, lower, loop⟩ := finite_walk path length hops
    rw [closed] at loop
    have repeats (times : ℕ) : f^[times * duration] (path 0) = path 0 := by
      induction times with
      | zero => simp
      | succ times induction => rw [Nat.succ_mul, Function.iterate_add_apply, loop, induction]
    obtain ⟨time, hit⟩ := solved (path 0) seed.pos
    have large := Nat.mul_le_mul_left (time + 1) (by omega : 1 ≤ duration)
    have small := stays_below_one hit (by omega : time ≤ (time + 1) * duration)
    rw [repeats] at small
    exact (Nat.not_lt_of_ge small) seed.one_lt
  · intro path chain
    obtain ⟨time, hit⟩ := solved (path 0) (chain 0).1.1.pos
    have hops (index : ℕ) (_ : index < time) :=
      edge_realizes (chain index).1.1 (chain index).1.2.1 (chain (index + 1)).1.1.one_lt (chain index).2
    obtain ⟨duration, lower, visit⟩ := finite_walk path time hops
    have small := stays_below_one hit lower
    rw [visit] at small
    exact False.elim ((Nat.not_lt_of_ge small) (chain time).1.1.one_lt)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339991.main := by
  intro acyclic bounded start positive
  by_contra missing
  let Bad := {prime : ℕ // prime.Prime ∧ Odd prime ∧ ¬ ∃ time : ℕ, f^[time] prime = 1}
  have inherits {source target time : ℕ} (bad : ¬ ∃ steps : ℕ, f^[steps] source = 1)
      (hit : f^[time] source = target) : ¬ ∃ steps : ℕ, f^[steps] target = 1 :=
    fun good => bad (join_hits hit good)
  obtain ⟨width, time, terminal, _, route⟩ := first_prefix start positive
  have seed := terminal.resolve_left (fun one => missing ⟨time, route.trans one⟩)
  let first : Bad := ⟨start / 2 ^ width, seed.1, seed.2, inherits missing route⟩
  have next (source : Bad) : ∃ target : Bad, ∃ width : ℕ,
      target.val = (source.val ^ 2 - 1) / 2 ^ width ∧
      ∀ bit < width, ¬ (((source.val ^ 2 - 1) / 2 ^ bit).Prime ∧ Odd ((source.val ^ 2 - 1) / 2 ^ bit)) := by
    let raised := source.val ^ 2 - 1
    have large := Nat.pow_le_pow_left source.property.1.two_le 2
    obtain ⟨width, time, terminal, skips, reach⟩ := first_prefix raised (by dsimp [raised]; omega)
    have visited : f^[time + 1] source.val = raised / 2 ^ width := by
      rw [Function.iterate_succ_apply, odd_prime _ source.property.2.1 source.property.1]; exact reach
    have cannot := inherits source.property.2.2 visited
    have pair := terminal.resolve_left (fun one => source.property.2.2 ⟨time + 1, visited.trans one⟩)
    exact ⟨⟨raised / 2 ^ width, pair.1, pair.2, cannot⟩, width, rfl, skips⟩
  choose advance edge using next
  let path := fun index : ℕ => (advance^[index] first).val
  have nodes (index : ℕ) : (path index).Prime ∧ Odd (path index) ∧
      ∀ exponent : ℕ, path index ≠ 2 ^ (exponent + 1) - 1 ∧ path index ≠ 2 ^ exponent + 1 := by
    let here := advance^[index] first
    refine ⟨here.property.1, here.property.2.1, fun exponent => ⟨?_, ?_⟩⟩
    · intro equal
      apply here.property.2.2
      change ∃ time : ℕ, f^[time] (path index) = 1
      rw [equal]; exact minus_family exponent
    · intro equal
      apply here.property.2.2
      change ∃ time : ℕ, f^[time] (path index) = 1
      rw [equal]; exact plus_family exponent
  have steps (index : ℕ) : ∃ width : ℕ, path (index + 1) = ((path index) ^ 2 - 1) / 2 ^ width ∧
      ∀ bit < width, ¬ ((((path index) ^ 2 - 1) / 2 ^ bit).Prime ∧ Odd (((path index) ^ 2 - 1) / 2 ^ bit)) := by
    simpa only [path, Function.iterate_succ_apply'] using edge (advance^[index] first)
  obtain ⟨cap, bound⟩ := bounded path (fun index => ⟨nodes index, steps index⟩)
  let pigeon := fun index : ℕ => (⟨path index, by have := bound index; omega⟩ : Fin (cap + 1))
  obtain ⟨firstIndex, lastIndex, distinct, equal⟩ := Finite.exists_ne_map_eq_of_infinite pigeon
  have same : path firstIndex = path lastIndex := congrArg Fin.val equal
  have noLoop (left right : ℕ) (ordered : left < right) (endpoints : path right = path left) : False := by
    let shifted := fun index : ℕ => path (left + index)
    have avoid := acyclic (right - left) (by omega) shifted (fun index _ => ⟨nodes (left + index), steps (left + index)⟩)
    apply avoid
    change path (left + (right - left)) = path (left + 0)
    rw [show left + (right - left) = right by omega, Nat.add_zero, endpoints]
  rcases lt_or_gt_of_ne distinct with below | above
  · exact noLoop firstIndex lastIndex below same.symm
  · exact noLoop lastIndex firstIndex above same

theorem reduced_iff : (type_of% @OMA.S_oeis_a339991.main) ↔ H1 ∧ H2 :=
  ⟨necessary, fun cases => main cases.1 cases.2⟩

end OMA.R_oeis_a339991_R2
