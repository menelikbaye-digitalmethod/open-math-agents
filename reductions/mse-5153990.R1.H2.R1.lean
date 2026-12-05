import OMAReductions.R_mse_5153990_R1

namespace OMA.R_mse_5153990_R1_H2_R1

open OMA.S_mse_5153990

private theorem square_parity (number : ℕ) : number ^ 2 % 2 = number % 2 := by
  have table : ∀ residue : Fin 2, residue.val ^ 2 % 2 = residue.val := by decide
  rw [Nat.pow_mod]
  exact table ⟨number % 2, Nat.mod_lt _ (by decide)⟩

private theorem leg_gap {small large hypotenuse area : ℕ} (order : small ≤ large)
    (square : small ^ 2 + large ^ 2 = hypotenuse ^ 2) (product : small * large = 2 * area) :
    (large - small) ^ 2 + 4 * area = hypotenuse ^ 2 := by
  obtain ⟨difference, rfl⟩ := Nat.exists_eq_add_of_le order
  simp only [Nat.add_sub_cancel_left]
  nlinarith only [square, product]

theorem radius_criterion (area : ℕ) : IsPythagorean area ↔
    ∃ radius semi gap : ℕ, 0 < radius ∧ radius < semi ∧ radius * semi = area ∧
      gap ^ 2 + 4 * area = (semi - radius) ^ 2 := by
  constructor
  · rintro ⟨positive, first, second, hypotenuse, firstPos, secondPos, hypPos, square, product⟩
    have totalSquare : (first + second) ^ 2 = hypotenuse ^ 2 + 4 * area := by nlinarith only [square, product]
    have parity : (first + second) % 2 = hypotenuse % 2 := by
      have firstParity := square_parity (first + second)
      have hypParity := square_parity hypotenuse
      omega
    have order : hypotenuse < first + second := by
      by_contra! opposite
      have bigger := Nat.pow_le_pow_left opposite 2
      omega
    let radius := (first + second - hypotenuse) / 2
    have twice : first + second = hypotenuse + 2 * radius := by dsimp only [radius]; omega
    have radPos : 0 < radius := by omega
    have scaled : (hypotenuse + 2 * radius) ^ 2 = hypotenuse ^ 2 + 4 * area := twice ▸ totalSquare
    have fact : radius * (hypotenuse + radius) = area := by nlinarith only [scaled]
    rcases Nat.le_total first second with ascend | descend
    · exact ⟨radius, hypotenuse + radius, second - first, radPos, by omega, fact, by simpa using leg_gap ascend square product⟩
    · have gap := leg_gap descend (by simpa [add_comm] using square) (by simpa [mul_comm] using product)
      exact ⟨radius, hypotenuse + radius, first - second, radPos, by omega, fact, by simpa using gap⟩
  · rintro ⟨radius, semi, gap, positive, order, product, discriminant⟩
    let hypotenuse := semi - radius
    have decomposition : semi = hypotenuse + radius := by dsimp only [hypotenuse]; omega
    have hypPos : 0 < hypotenuse := by dsimp only [hypotenuse]; omega
    have areaPos : 0 < area := product ▸ Nat.mul_pos positive (by omega)
    change gap ^ 2 + 4 * area = hypotenuse ^ 2 at discriminant
    have direct : (semi + radius) ^ 2 = gap ^ 2 + 8 * area := by
      rw [decomposition] at product ⊢
      nlinarith only [product, discriminant]
    have below : gap < semi + radius := by
      by_contra! opposite
      have bigger := Nat.pow_le_pow_left opposite 2
      omega
    have parity : (semi + radius) % 2 = gap % 2 := by
      have firstParity := square_parity (semi + radius)
      have gapParity := square_parity gap
      omega
    let short := (semi + radius - gap) / 2
    have total : semi + radius = 2 * short + gap := by dsimp only [short]; omega
    have shortPos : 0 < short := by omega
    rw [total] at direct
    have legs : short * (short + gap) = 2 * area := by nlinarith only [direct]
    refine ⟨areaPos, short, short + gap, hypotenuse, shortPos, by omega, hypPos, ?_, legs⟩
    nlinarith only [legs, discriminant]

theorem narrow_radius {area radius semi gap : ℕ} (positive : 0 < radius) (order : radius < semi)
    (product : radius * semi = area) (disc : gap ^ 2 + 4 * area = (semi - radius) ^ 2) : 5 * radius < semi := by
  by_contra! capped
  have smaller := Nat.mul_lt_mul_of_pos_left order positive
  have upper := Nat.mul_le_mul_left semi capped
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le order.le
  simp only [Nat.add_sub_cancel_left] at disc
  nlinarith only [product, disc, smaller, upper, sq_nonneg (gap : ℤ)]

theorem divisor_cover (parts : List (ℕ × ℕ)) (primes : ∀ pair ∈ parts, pair.1.Prime) (accept : ℕ → Bool)
    (start divisor : ℕ) (divides : divisor ∣ (parts.map (fun pair => pair.1 ^ pair.2)).prod)
    (table : (parts.foldr (fun (pair : ℕ × ℕ) (rest : ℕ → Bool) (subtotal : ℕ) =>
      (List.range (pair.2 + 1)).all fun exponent => rest (subtotal * pair.1 ^ exponent)) accept) start = true) :
    accept (start * divisor) = true := by
  induction parts generalizing start divisor with
  | nil =>
    have equal : divisor = 1 := Nat.dvd_one.mp (by simpa using divides)
    simpa [equal] using table
  | cons head tail induction =>
    change divisor ∣ head.1 ^ head.2 * (tail.map (fun pair => pair.1 ^ pair.2)).prod at divides
    obtain ⟨first, rest, left, right, equal⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    obtain ⟨exponent, small, power⟩ := (Nat.dvd_prime_pow (primes head (by simp))).mp left
    simp only [List.foldr_cons, List.all_eq_true, List.mem_range] at table
    have sub := induction (fun pair member => primes pair (by simp [member])) (start * head.1 ^ exponent) rest right
      (table exponent (by omega))
    simpa only [equal, power, Nat.mul_assoc] using sub

theorem reject_factored (area : ℕ) (parts sieves : List (ℕ × ℕ)) (product : (parts.map (fun pair => pair.1 ^ pair.2)).prod = area)
    (primes : ∀ pair ∈ parts, pair.1.Prime)
    (valid : ∀ pair ∈ sieves, 0 < pair.1 ∧ ∀ residue : Fin pair.1, pair.2.testBit (residue.val ^ 2 % pair.1) = true)
    (checked : (parts.foldr (fun (pair : ℕ × ℕ) (rest : ℕ → Bool) (subtotal : ℕ) =>
      (List.range (pair.2 + 1)).all fun exponent => rest (subtotal * pair.1 ^ exponent))
      (fun radius : ℕ => let semi := area / radius; let square := (semi - radius) ^ 2;
        decide (semi ≤ 5 * radius ∨ square < 4 * area) || sieves.any (fun pair => !(pair.2.testBit ((square - 4 * area) % pair.1))))) 1 = true) : ¬ IsPythagorean area := by
  intro triangle
  obtain ⟨radius, semi, gap, positive, order, factor, disc⟩ := (radius_criterion area).mp triangle
  let accept := fun radius : ℕ =>
    let semi := area / radius
    let square := (semi - radius) ^ 2
    decide (semi ≤ 5 * radius ∨ square < 4 * area) || sieves.any fun pair => !(pair.2.testBit ((square - 4 * area) % pair.1))
  have divides : radius ∣ (parts.map (fun pair => pair.1 ^ pair.2)).prod := by
    rw [product]; exact ⟨semi, factor.symm⟩
  have verdict := divisor_cover parts primes accept 1 radius divides checked
  have quotient : area / radius = semi := by rw [← factor, Nat.mul_div_cancel_left _ positive]
  simp only [Nat.one_mul, accept, quotient, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at verdict
  have narrow := narrow_radius positive order factor disc
  rcases verdict with small | ⟨pair, member, misses⟩
  · omega
  · obtain ⟨nonzero, allSquares⟩ := valid pair member
    have hit := allSquares ⟨gap % pair.1, Nat.mod_lt _ nonzero⟩
    change pair.2.testBit ((gap % pair.1) ^ 2 % pair.1) = true at hit
    rw [← Nat.pow_mod] at hit
    rw [show (semi - radius) ^ 2 - 4 * area = gap ^ 2 by omega, hit] at misses
    contradiction

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem window (index : ℕ) (small : index ≤ 120) (multiple : 12 ∣ index) :
    ¬ IsPythagorean (Nat.fib index) := by
  let sieves : List (ℕ × ℕ) := [(29, 0x13d122f3), (53, 0x12dd703303aed3), (157, 0x161fb414d76af63826461899071bd5baca0b7e1b), (37, 0x165e211e9b), (173, 0x1299e1f15fb456f22411973a620913da8b7ea3e1e653), (181, 0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b), (71, 0x1164729716b1d977f), (103, 0x16380e9115bd964257768fe397), (113, 0x1a75e89ae2121f33e1211d645eb97), (43, 0x35883a3ee53), (17, 0x1a317)]
  have valid : ∀ pair ∈ sieves, 0 < pair.1 ∧ ∀ residue : Fin pair.1, pair.2.testBit (residue.val ^ 2 % pair.1) = true := by
    intro pair member; simp only [sieves, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have result_12 : ¬ IsPythagorean (Nat.fib 12) := by
    rw [show Nat.fib 12 = 144 by norm_num]
    apply reject_factored _ [(2, 4), (3, 2)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> norm_num
  have result_24 : ¬ IsPythagorean (Nat.fib 24) := by
    rw [show Nat.fib 24 = 46368 by norm_num]
    apply reject_factored _ [(2, 5), (3, 2), (7, 1), (23, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> norm_num
  have result_36 : ¬ IsPythagorean (Nat.fib 36) := by
    rw [show Nat.fib 36 = 14930352 by norm_num]
    apply reject_factored _ [(2, 4), (3, 3), (17, 1), (19, 1), (107, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_48 : ¬ IsPythagorean (Nat.fib 48) := by
    rw [show Nat.fib 48 = 4807526976 by norm_num]
    apply reject_factored _ [(2, 6), (3, 2), (7, 1), (23, 1), (47, 1), (1103, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_60 : ¬ IsPythagorean (Nat.fib 60) := by
    rw [show Nat.fib 60 = 1548008755920 by norm_num]
    apply reject_factored _ [(2, 4), (3, 2), (5, 1), (11, 1), (31, 1), (41, 1), (61, 1), (2521, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_72 : ¬ IsPythagorean (Nat.fib 72) := by
    rw [show Nat.fib 72 = 498454011879264 by norm_num]
    apply reject_factored _ [(2, 5), (3, 3), (7, 1), (17, 1), (19, 1), (23, 1), (107, 1), (103681, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_84 : ¬ IsPythagorean (Nat.fib 84) := by
    rw [show Nat.fib 84 = 160500643816367088 by norm_num]
    apply reject_factored _ [(2, 4), (3, 2), (13, 1), (29, 1), (83, 1), (211, 1), (281, 1), (421, 1), (1427, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_96 : ¬ IsPythagorean (Nat.fib 96) := by
    rw [show Nat.fib 96 = 51680708854858323072 by norm_num]
    apply reject_factored _ [(2, 7), (3, 2), (7, 1), (23, 1), (47, 1), (769, 1), (1103, 1), (2207, 1), (3167, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_108 : ¬ IsPythagorean (Nat.fib 108) := by
    rw [show Nat.fib 108 = 16641027750620563662096 by norm_num]
    apply reject_factored _ [(2, 4), (3, 4), (17, 1), (19, 1), (53, 1), (107, 1), (109, 1), (5779, 1), (11128427, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result_120 : ¬ IsPythagorean (Nat.fib 120) := by
    rw [show Nat.fib 120 = 5358359254990966640871840 by norm_num]
    apply reject_factored _ [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (23, 1), (31, 1), (41, 1), (61, 1), (241, 1), (2161, 1), (2521, 1), (20641, 1)] sieves (by decide +kernel) ?_ valid (by decide +kernel)
    intro pair member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨step, rfl⟩ := multiple
  have cases : step = 0 ∨ step = 1 ∨ step = 2 ∨ step = 3 ∨ step = 4 ∨ step = 5 ∨ step = 6 ∨ step = 7 ∨ step = 8 ∨ step = 9 ∨ step = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [IsPythagorean]
  · exact result_12
  · exact result_24
  · exact result_36
  · exact result_48
  · exact result_60
  · exact result_72
  · exact result_84
  · exact result_96
  · exact result_108
  · exact result_120

theorem square_class {number modulus : ℕ} (positive : 0 < modulus) {gap : ℕ} (square : number = gap ^ 2) :
    ∃ residue : Fin modulus, residue.val ^ 2 % modulus = number % modulus := by
  exact ⟨⟨gap % modulus, Nat.mod_lt _ positive⟩, by rw [square]; exact (Nat.pow_mod _ _ _).symm⟩

private theorem normalize_pair {radius semi area gap : ℕ} (positive : 0 < radius) (narrow : 5 * radius < semi)
    (product : radius * semi = area) (disc : gap ^ 2 + 4 * area = (semi - radius) ^ 2) :
    ∃ scale small large difference : ℕ, scale = radius.gcd semi ∧ 0 < small ∧ 5 * small < large ∧
      Nat.Coprime small large ∧ area = scale ^ 2 * (small * large) ∧
      difference ^ 2 + 4 * (small * large) = (large - small) ^ 2 := by
  let scale := radius.gcd semi
  have scalePos : 0 < scale := Nat.gcd_pos_of_pos_left _ positive
  let small := radius / scale
  let large := semi / scale
  have first : scale * small = radius := Nat.mul_div_cancel' (Nat.gcd_dvd_left radius semi)
  have second : scale * large = semi := Nat.mul_div_cancel' (Nat.gcd_dvd_right radius semi)
  have smallPos : 0 < small := Nat.pos_of_ne_zero (fun zero => positive.ne' (by rw [← first, zero, Nat.mul_zero]))
  have reducedNarrow : 5 * small < large := by
    apply (Nat.mul_lt_mul_left scalePos).mp
    rw [show scale * (5 * small) = 5 * radius by rw [← first]; ring, second]
    exact narrow
  have cop : Nat.Coprime small large := Nat.coprime_div_gcd_div_gcd scalePos
  have areaShape : area = scale ^ 2 * (small * large) := by rw [← product, ← first, ← second]; ring
  have delta : semi - radius = scale * (large - small) := by rw [Nat.mul_sub, first, second]
  rw [areaShape, delta, mul_pow] at disc
  have divides : scale ^ 2 ∣ gap ^ 2 := by
    have added : scale ^ 2 ∣ 4 * (scale ^ 2 * (small * large)) := (dvd_mul_right (scale ^ 2) (small * large)).mul_left 4
    apply (Nat.dvd_add_iff_left added).mpr
    rw [disc]; exact dvd_mul_right _ _
  have dividesGap : scale ∣ gap := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp divides
  obtain ⟨difference, gapEq⟩ := dividesGap
  refine ⟨scale, small, large, difference, rfl, smallPos, reducedNarrow, cop, areaShape, ?_⟩
  apply (Nat.mul_left_cancel (Nat.pow_pos scalePos) : scale ^ 2 * _ = scale ^ 2 * _ → _)
  rw [gapEq, mul_pow] at disc
  calc
    scale ^ 2 * (difference ^ 2 + 4 * (small * large)) = scale ^ 2 * difference ^ 2 + 4 * (scale ^ 2 * (small * large)) := by ring
    _ = scale ^ 2 * (large - small) ^ 2 := disc

def H1 : Prop := ∀ index : ℕ, 120 < index → 12 ∣ index → ∀ radius semi : ℕ,
  0 < radius → 5 * radius < semi → radius * semi = Nat.fib index →
  4 * Nat.fib index ≤ (semi - radius) ^ 2 → Nat.Coprime radius semi →
  ∃ prime : ℕ, prime.Prime ∧ ∀ residue : Fin prime,
    residue.val ^ 2 % prime ≠ ((semi - radius) ^ 2 - 4 * Nat.fib index) % prime

def H2 : Prop := ∀ index : ℕ, 120 < index → 12 ∣ index → ∀ scale small large : ℕ,
  1 < scale → 0 < small → 5 * small < large → Nat.Coprime small large →
  Nat.fib index = scale ^ 2 * (small * large) →
  4 * (small * large) ≤ (large - small) ^ 2 →
  ∃ prime : ℕ, prime.Prime ∧ ∀ residue : Fin prime,
    residue.val ^ 2 % prime ≠ ((large - small) ^ 2 - 4 * (small * large)) % prime

theorem main : H1 → H2 → OMA.R_mse_5153990_R1.H2 := by
  intro primitive imprimitive index multiple triangle
  by_cases lo : index ≤ 120
  · exact window index lo multiple triangle
  obtain ⟨radius, semi, gap, positive, order, product, disc⟩ := (radius_criterion _).mp triangle
  have narrow := narrow_radius positive order product disc
  by_cases cop : Nat.Coprime radius semi
  · obtain ⟨prime, hp, forbid⟩ := primitive index (by omega) multiple radius semi positive narrow product (by omega) cop
    obtain ⟨residue, same⟩ := square_class (modulus := prime) hp.pos (gap := gap)
      (by omega : (semi - radius) ^ 2 - 4 * Nat.fib index = gap ^ 2)
    exact forbid residue same
  · obtain ⟨scale, small, large, difference, scaleEq, smallPos, bound, normalized, area, grid⟩ :=
      normalize_pair positive narrow product disc
    have scalePos := Nat.gcd_pos_of_pos_left semi positive
    have notOne : radius.gcd semi ≠ 1 := cop
    obtain ⟨prime, hp, forbid⟩ := imprimitive index (by omega) multiple scale small large (by omega) smallPos bound normalized area (by omega)
    obtain ⟨residue, same⟩ := square_class (modulus := prime) hp.pos (gap := difference)
      (by omega : (large - small) ^ 2 - 4 * (small * large) = difference ^ 2)
    exact forbid residue same

end OMA.R_mse_5153990_R1_H2_R1
