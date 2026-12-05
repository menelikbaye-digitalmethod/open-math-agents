import OMAStatements.S_mo_269080

-- Credit: @ordinarybob

namespace OMA.R_mo_269080_R1

open OMA.S_mo_269080

def H1 : Prop := ∀ root : ℕ, 256 < root → ¬ (2 * root - 1).Prime →
  ∃ scale kernel : ℕ, 0 < scale ∧ 1 < kernel ∧ Squarefree kernel ∧
    let candidate := scale ^ 2 * kernel ^ 3
    Nat.Coprime (root ^ 2) candidate ∧ candidate < root ^ 2 ∧ (root ^ 2 - candidate).Prime

def H2 : Prop := ∀ scale kernel : ℕ, 0 < scale → 1 < kernel → Squarefree kernel →
  let input := scale ^ 2 * kernel ^ 3
  10000 < input →
  (∀ root : ℕ, 0 < root → root ^ 2 < input → ¬ (input - root ^ 2).Prime) →
  ∃ other seed : ℕ, 0 < other ∧ 1 < seed ∧ Squarefree seed ∧
    let candidate := other ^ 2 * seed ^ 3
    Nat.Coprime input candidate ∧ candidate < input ∧ (input - candidate).Prime

lemma form_powerful {scale kernel : ℕ} (hs : 0 < scale) (hk : 0 < kernel) :
    Powerful (scale ^ 2 * kernel ^ 3) := by
  refine ⟨by positivity, ?_⟩
  intro prime hp divisor
  rcases hp.dvd_mul.mp divisor with left | right
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow left) 2) _
  · have smaller := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow right) 2
    exact dvd_mul_of_dvd_right (smaller.trans (pow_dvd_pow kernel (by decide : 2 ≤ 3))) _

lemma normal_form {input : ℕ} (powerful : Powerful input) :
    ∃ scale kernel : ℕ, 0 < scale ∧ 0 < kernel ∧ Squarefree kernel ∧ input = scale ^ 2 * kernel ^ 3 := by
  obtain ⟨kernel, whole, hk, hw, shape, squarefree⟩ := Nat.sq_mul_squarefree_of_pos powerful.1
  have subset : kernel.primeFactors ⊆ whole.primeFactors := by
    intro prime member
    obtain ⟨hp, divides, _⟩ := Nat.mem_primeFactors.mp member
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, ?_, hw.ne'⟩
    by_contra free
    have inInput : prime ∣ input := shape ▸ divides.trans (dvd_mul_left kernel (whole ^ 2))
    have squareDiv : prime ^ 2 ∣ whole ^ 2 * kernel := by simpa only [shape] using powerful.2 prime hp inInput
    have coprime := ((hp.coprime_iff_not_dvd.mpr free).pow_left 2).pow_right 2
    have bad := coprime.dvd_of_dvd_mul_left squareDiv
    exact Nat.squarefree_iff_prime_squarefree.mp squarefree prime hp (by simpa [pow_two] using bad)
  have divides : kernel ∣ whole := by
    rw [← Nat.prod_primeFactors_of_squarefree squarefree]
    exact (Nat.prod_primeFactors_dvd_iff hw.ne').2 subset
  obtain ⟨scale, factor⟩ := divides
  have hs : 0 < scale := by by_contra! zero; simp [show scale = 0 by omega] at factor; omega
  exact ⟨scale, kernel, hs, hk, squarefree, by rw [← shape, factor]; ring⟩

lemma normal_form_unique {scale kernel other seed : ℕ} (hs : 0 < scale) (ho : 0 < other)
    (hk : Squarefree kernel) (hb : Squarefree seed) (eqn : scale ^ 2 * kernel ^ 3 = other ^ 2 * seed ^ 3) :
    scale = other ∧ kernel = seed := by
  have valuations (prime : ℕ) : scale.factorization prime = other.factorization prime ∧
      kernel.factorization prime = seed.factorization prime := by
    have eqVal := congrArg (fun value : ℕ => value.factorization prime) eqn
    change (scale ^ 2 * kernel ^ 3).factorization prime = (other ^ 2 * seed ^ 3).factorization prime at eqVal
    simp only [Nat.factorization_mul (pow_ne_zero 2 hs.ne') (pow_ne_zero 3 hk.ne_zero),
      Nat.factorization_mul (pow_ne_zero 2 ho.ne') (pow_ne_zero 3 hb.ne_zero), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at eqVal
    have left := hk.natFactorization_le_one prime
    have right := hb.natFactorization_le_one prime
    omega
  exact ⟨Nat.eq_of_factorization_eq hs.ne' ho.ne' (fun prime => (valuations prime).1),
    Nat.eq_of_factorization_eq hk.ne_zero hb.ne_zero (fun prime => (valuations prime).2)⟩

lemma primitive {input candidate prime : ℕ} (hn : Powerful input) (hm : Powerful candidate)
    (hp : prime.Prime) (sum : input = candidate + prime) : input.Coprime candidate := by
  apply Nat.coprime_of_dvd
  intro divisor hd left right
  have whole := hn.2 divisor hd left
  rw [sum] at whole
  have squareDiv : divisor ^ 2 ∣ prime := (Nat.dvd_add_right (hm.2 divisor hd right)).mp whole
  have inPrime := (dvd_pow_self divisor (by decide : 2 ≠ 0)).trans squareDiv
  rcases (Nat.dvd_prime hp).mp inPrime with one | equal
  · exact hd.ne_one one
  · have le := Nat.le_of_dvd hp.pos squareDiv
    have two := hd.two_le
    rw [← equal] at le; nlinarith

lemma positive_square {root : ℕ} (positive : 0 < root) : Powerful (root ^ 2) := by
  simpa using form_powerful positive (show 0 < 1 by decide)

lemma adjacent {root small prime : ℕ} (hs : 0 < small) (hp : prime.Prime) (eqn : root ^ 2 = small ^ 2 + prime) :
    prime = 2 * root - 1 := by
  have order : small < root := by
    by_contra! rev
    have h := Nat.pow_le_pow_left rev 2
    have pos := hp.pos
    omega
  obtain ⟨gap, hgap⟩ := Nat.exists_eq_add_of_le order.le
  have factor : prime = gap * (root + small) := by rw [hgap] at eqn ⊢; nlinarith only [eqn]
  rcases (Nat.dvd_prime hp).mp (show gap ∣ prime from ⟨_, factor⟩) with one | same
  · rw [one, Nat.one_mul] at factor; omega
  · have large := lt_mul_of_one_lt_right hp.pos (show 1 < root + small by omega)
    rw [same] at factor; omega

lemma square_witness_iff {root : ℕ} (hr : 1 < root) :
    (∃ small prime : ℕ, 0 < small ∧ prime.Prime ∧ root ^ 2 = small ^ 2 + prime) ↔ (2 * root - 1).Prime := by
  constructor
  · rintro ⟨small, prime, hs, hp, e⟩; rwa [← adjacent hs hp e]
  · intro hp
    obtain ⟨prev, rfl⟩ : ∃ prev, root = prev + 1 := ⟨root - 1, by omega⟩
    exact ⟨prev, 2 * (prev + 1) - 1, by omega, hp, by rw [show 2 * (prev + 1) - 1 = 2 * prev + 1 by omega]; ring⟩

lemma extract {input : ℕ} (hn : Powerful input)
    (none : ∀ root : ℕ, 0 < root → root ^ 2 < input → ¬ (input - root ^ 2).Prime)
    (witness : ∃ candidate prime : ℕ, Powerful candidate ∧ prime.Prime ∧ input = candidate + prime) :
    ∃ scale kernel : ℕ, 0 < scale ∧ 1 < kernel ∧ Squarefree kernel ∧
      let candidate := scale ^ 2 * kernel ^ 3
      input.Coprime candidate ∧ candidate < input ∧ (input - candidate).Prime := by
  obtain ⟨candidate, prime, hm, hp, sum⟩ := witness
  have coprime := primitive hn hm hp sum
  have pos := hp.pos
  have smaller : candidate < input := by omega
  have diff : (input - candidate).Prime := by simpa [sum] using hp
  obtain ⟨scale, kernel, hs, hk, squarefree, form⟩ := normal_form hm
  have nontrivial : 1 < kernel := by
    by_contra! low
    have square : candidate = scale ^ 2 := by simpa [show kernel = 1 by omega] using form
    exact none scale hs (square ▸ smaller) (square ▸ diff)
  exact ⟨scale, kernel, hs, nontrivial, squarefree, form ▸ coprime, form ▸ smaller, form ▸ diff⟩

lemma converse (allInputs : ∀ input : ℕ, 1 < input → Powerful input →
    ∃ candidate prime : ℕ, Powerful candidate ∧ prime.Prime ∧ input = candidate + prime) : H1 ∧ H2 := by
  constructor
  · intro root large composite
    have hn := positive_square (show 0 < root by omega)
    have size : 1 < root ^ 2 := one_lt_pow' (show 1 < root by omega) (by decide)
    apply extract hn _ (allInputs _ size hn)
    intro small pos less hp
    have eqn : root ^ 2 = small ^ 2 + (root ^ 2 - small ^ 2) := by omega
    exact composite ((adjacent pos hp eqn) ▸ hp)
  · intro scale kernel hs hk _; dsimp only; intro _ none
    have hn := form_powerful hs (show 0 < kernel by omega)
    have big := one_lt_pow' hk (show 3 ≠ 0 by decide)
    have pos : 0 < scale ^ 2 := Nat.pow_pos hs
    have size : 1 < scale ^ 2 * kernel ^ 3 := lt_of_lt_of_le big (Nat.le_mul_of_pos_left _ pos)
    exact extract hn none (allInputs _ size hn)

lemma bounded_prime (value : ℕ) :
    (decide (2 ≤ value) && (List.range (value.sqrt + 1)).all (fun divisor => decide (divisor < 2 ∨ value % divisor ≠ 0))) = true ↔ value.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨large, divisors⟩
    refine ⟨large, fun divisor lower upper divides => ?_⟩
    rcases divisors divisor (by omega) with small | residue
    · omega
    · exact residue (Nat.dvd_iff_mod_eq_zero.mp divides)
  · rintro ⟨large, prime⟩
    refine ⟨large, fun divisor upper => ?_⟩
    by_cases small : divisor < 2
    · exact Or.inl small
    · exact Or.inr fun zero => prime divisor (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr zero)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma small_squares {root : ℕ} (hr : 1 < root) (bound : root ≤ 256) (gap : ¬ (2 * root - 1).Prime) :
    ∃ scale kernel : ℕ, 0 < scale ∧ 0 < kernel ∧ scale ^ 2 * kernel ^ 3 < root ^ 2 ∧
      (root ^ 2 - scale ^ 2 * kernel ^ 3).Prime := by
  letI fastPrime (value : ℕ) : Decidable value.Prime := decidable_of_iff _ (bounded_prime value)
  let pairs : List (ℕ × ℕ) := [(1,2),(1,3),(2,2),(3,2),(2,3),(1,5),(4,2),(5,2),(3,3),(6,2),
    (1,7),(7,2),(8,2),(5,3),(3,5),(7,3),(1,11),(9,3)]
  let good := fun index : ℕ => pairs.any (fun pair => decide (0 < pair.1 ∧ 0 < pair.2 ∧
    pair.1 ^ 2 * pair.2 ^ 3 < index ^ 2 ∧ (index ^ 2 - pair.1 ^ 2 * pair.2 ^ 3).Prime))
  have checks : ∀ block offset : Fin 16, let value := 16 * block.val + offset.val + 1
      1 < value → ¬ (2 * value - 1).Prime → good value = true := by
    intro block; fin_cases block <;> decide +revert +kernel
  have tested := checks ⟨(root - 1) / 16, by omega⟩ ⟨(root - 1) % 16, by omega⟩
  dsimp only at tested
  rw [show 16 * ((root - 1) / 16) + (root - 1) % 16 + 1 = root by omega] at tested
  obtain ⟨pair, _, found⟩ := List.any_eq_true.mp (tested hr gap)
  exact ⟨pair.1, pair.2, of_decide_eq_true found⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma small_nonsquares {scale kernel : ℕ} (hs : 0 < scale) (hk : 1 < kernel) (sqfree : Squarefree kernel)
    (bound : scale ^ 2 * kernel ^ 3 ≤ 10000) :
    ∃ root : ℕ, 0 < root ∧ root ^ 2 < scale ^ 2 * kernel ^ 3 ∧ (scale ^ 2 * kernel ^ 3 - root ^ 2).Prime := by
  letI fastPrime (value : ℕ) : Decidable value.Prime := decidable_of_iff _ (bounded_prime value)
  let choices : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,17]
  let good := fun input : ℕ => choices.any (fun root => decide (0 < root ∧ root ^ 2 < input ∧ (input - root ^ 2).Prime))
  have cert : ∀ base : Fin 22, ∀ index : Fin 101, 1 < base.val → Squarefree base.val → 0 < index.val →
      index.val ^ 2 * base.val ^ 3 ≤ 10000 → good (index.val ^ 2 * base.val ^ 3) = true := by
    intro base; fin_cases base <;> decide +revert +kernel
  have baseBound : kernel < 22 := by
    by_contra! large
    have upper := Nat.le_mul_of_pos_left (kernel ^ 3) (Nat.pow_pos hs : 0 < scale ^ 2)
    have lower := Nat.pow_le_pow_left large 3; omega
  have scaleBound : scale < 101 := by
    by_contra! large
    have upper := Nat.le_mul_of_pos_right (scale ^ 2) (Nat.pow_pos (show 0 < kernel by omega) : 0 < kernel ^ 3)
    have lower := Nat.pow_le_pow_left large 2; omega
  obtain ⟨root, _, found⟩ := List.any_eq_true.mp (cert ⟨kernel, baseBound⟩ ⟨scale, scaleBound⟩ hk sqfree hs bound)
  exact ⟨root, of_decide_eq_true found⟩

lemma use_form {input scale kernel : ℕ} (hs : 0 < scale) (hk : 0 < kernel)
    (small : scale ^ 2 * kernel ^ 3 < input) (hp : (input - scale ^ 2 * kernel ^ 3).Prime) :
    ∃ candidate prime : ℕ, Powerful candidate ∧ prime.Prime ∧ input = candidate + prime :=
  ⟨_, _, form_powerful hs hk, hp, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_269080.main := by
  intro square nonsquare input large powerful
  obtain ⟨scale, kernel, hs, hk, squarefree, form⟩ := normal_form powerful
  by_cases one : kernel = 1
  · have shape : input = scale ^ 2 := by simpa [one] using form
    have size : 1 < scale := by by_contra! small; have := Nat.pow_le_pow_left small 2; omega
    rw [shape]
    by_cases gap : (2 * scale - 1).Prime
    · obtain ⟨prev, prime, pos, hp, eqn⟩ := (square_witness_iff size).2 gap
      exact ⟨_, _, positive_square pos, hp, eqn⟩
    by_cases short : scale ≤ 256
    · obtain ⟨other, seed, ho, hb, less, hp⟩ := small_squares size short gap
      exact use_form ho hb less hp
    obtain ⟨other, seed, ho, hb, _, _, less, hp⟩ := square scale (by omega) gap
    exact use_form ho (by omega) less hp
  · by_cases found : ∃ root : ℕ, 0 < root ∧ root ^ 2 < input ∧ (input - root ^ 2).Prime
    · obtain ⟨root, pos, less, hp⟩ := found
      exact ⟨_, _, positive_square pos, hp, by omega⟩
    have none : ∀ root : ℕ, 0 < root → root ^ 2 < input → ¬ (input - root ^ 2).Prime :=
      fun root pos less hp => found ⟨root, pos, less, hp⟩
    rw [form] at none ⊢
    have long : 10000 < scale ^ 2 * kernel ^ 3 := by
      by_contra! short
      obtain ⟨root, pos, less, hp⟩ := small_nonsquares hs (by omega) squarefree short
      exact none root pos less hp
    obtain ⟨other, seed, ho, hb, _, _, less, hp⟩ := nonsquare scale kernel hs (by omega) squarefree long none
    exact use_form ho (by omega) less hp

end OMA.R_mo_269080_R1
