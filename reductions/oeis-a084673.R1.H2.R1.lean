import OMAReductions.R_oeis_a084673_R1

namespace OMA.R_oeis_a084673_R1_H2_R1

open OMA.S_oeis_a084673

def H1 : Prop :=
  ∀ n : ℕ, 32 < n →
    (∃ prime digit : ℕ, prime.Prime ∧ digit < 10 ∧ (Nat.digits 10 prime).count digit = n ∧ 10^(n+1) ≤ prime) →
    ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n

def H2 : Prop :=
  ∀ n : ℕ, 32 < n →
    (¬ ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n ∧ candidate ≤ 10^n+3*repunit n) →
    ∀ digit altered place prime : ℕ, 2 ≤ digit → digit < 10 → altered < 10 → altered ≠ digit → place ≤ n →
      prime.Prime → 10^n+3*repunit n ≤ prime → prime < 10^(n+1) →
      prime + digit*10^place = digit*repunit (n+1) + altered*10^place →
      ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n ∧ candidate ≤ prime

theorem repunitScale (width : ℕ) : 9*repunit width+1=10^width := by
  have congruent : (10:ℕ) ≡ 1 [MOD 9] := by decide
  have residue : 10^width%9 = 1 := Eq.trans (congruent.pow width) (by simp)
  have positive : 0 < (10:ℕ)^width := by positivity
  unfold repunit
  omega

theorem repunitStep (width : ℕ) : repunit (width+1) = 10*repunit width+1 := by
  have scale := repunitScale (width+1)
  rw [pow_succ, ← repunitScale width] at scale
  omega

theorem repunitTop (width : ℕ) : repunit (width+1) = 10^width + repunit width := by
  have := repunitScale width
  rw [repunitStep]; omega

theorem repeatedValue (digit width : ℕ) : Nat.ofDigits 10 (List.replicate width digit) = digit*repunit width := by
  induction width with
  | zero => simp [repunit]
  | succ width induction => rw [List.replicate_succ, Nat.ofDigits_cons, induction, repunitStep]; ring

theorem sameDigits {digits : List ℕ} {digit : ℕ} (count : digits.count digit=digits.length) :
    digits = List.replicate digits.length digit :=
  List.eq_replicate_of_mem (fun value member => ((List.count_eq_length.mp count) value member).symm)

theorem oneHole (digits : List ℕ) (digit : ℕ) (length : digits.length=digits.count digit+1) :
    ∃ low high altered : ℕ, altered ≠ digit ∧ low+high=digits.count digit ∧
      digits=List.replicate low digit ++ altered :: List.replicate high digit := by
  induction digits with
  | nil => simp at length
  | cons head tail induction =>
    by_cases equal : head=digit
    · subst head
      have shorter : tail.length=tail.count digit+1 := by simpa using length
      obtain ⟨low, high, altered, different, sum, form⟩ := induction shorter
      refine ⟨low+1, high, altered, different, ?_, ?_⟩
      · simp; omega
      · rw [List.replicate_succ, List.cons_append, ← form]
    · have full : tail.count digit=tail.length := by simp [equal] at length; omega
      refine ⟨0, tail.length, head, equal, by simp [equal,full], ?_⟩
      simpa using congrArg (head :: ·) (sameDigits full)

theorem changedValue (low high digit altered : ℕ) :
    Nat.ofDigits 10 (List.replicate low digit ++ altered :: List.replicate high digit) + digit*10^low =
      digit*repunit (low+high+1) + altered*10^low := by
  have shape : List.replicate low digit ++ digit :: List.replicate high digit = List.replicate (low+high+1) digit := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp; omega, ?_⟩
    intro value member
    rcases List.mem_append.mp member with left | right
    · exact List.eq_of_mem_replicate left
    · rcases List.mem_cons.mp right with same | tail
      · exact same
      · exact List.eq_of_mem_replicate tail
  have normal := congrArg (Nat.ofDigits 10) shape
  rw [repeatedValue] at normal
  rw [← normal]
  simp only [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_cons]
  ring

theorem candidateShort {width candidate : ℕ} (member : candidate ∈ candidateSet width) :
    candidate < 10^(width+1) := by
  have scale := repunitScale width
  have top := repunitTop width
  have positive : 0 < (10:ℕ)^width := by positivity
  rw [pow_succ]
  rcases member with ⟨place, _, _, equal⟩ | ⟨altered, place, _, small, inside, equal⟩
  · exact (equal.trans_le (Nat.sub_le _ _)).trans_lt (by omega)
  · have limit := Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide : 0<10) inside)
    omega

theorem shortForm {width prime digit : ℕ} (large : 1<width) (isPrime : prime.Prime)
    (decimal : digit<10) (count : (Nat.digits 10 prime).count digit=width) (short : prime<10^(width+1)) :
    prime ∈ candidateSet width ∨ ∃ altered place : ℕ, 2 ≤ digit ∧ altered<10 ∧ altered≠digit ∧ place≤width ∧
      10^width+3*repunit width ≤ prime ∧ prime+digit*10^place=digit*repunit (width+1)+altered*10^place := by
  have minWidth : width ≤ (Nat.digits 10 prime).length := count ▸ List.count_le_length
  have maxWidth := (Nat.digits_length_le_iff (by decide : 1<10) prime).mpr short
  have power : 100 ≤ (10:ℕ)^width := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 2≤width)
  have scale := repunitScale width
  by_cases exactWidth : (Nat.digits 10 prime).length=width
  · have repeated := sameDigits (count.trans exactWidth.symm)
    rw [exactWidth] at repeated
    have value := congrArg (Nat.ofDigits 10) repeated
    rw [Nat.ofDigits_digits, repeatedValue] at value
    have divides : repunit width ∣ prime := ⟨digit, by rw [value, Nat.mul_comm]⟩
    have equal := (Nat.dvd_prime_two_le isPrime (by omega : 2≤repunit width)).mp divides
    left
    exact Or.inl ⟨width, by omega, le_rfl, by rw [repunitTop]; omega⟩
  · have extra : (Nat.digits 10 prime).length=width+1 := by omega
    have atLeast := (Nat.lt_digits_length_iff (by decide : 1<10) prime).mp (by omega : width<(Nat.digits 10 prime).length)
    have odd : prime%2=1 := by have := isPrime.eq_two_or_odd; omega
    obtain ⟨low, high, altered, different, span, form⟩ := oneHole (Nat.digits 10 prime) digit (by omega)
    rw [count] at span
    have dsmall : altered<10 := Nat.digits_lt_base (by decide : 1<10) (by rw [form]; simp)
    have equation := changedValue low high digit altered
    rw [← form, Nat.ofDigits_digits, span] at equation
    by_cases zero : digit=0
    · subst digit
      simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at equation
      cases low with
      | zero => simp at equation; omega
      | succ place => rw [pow_succ, ← Nat.mul_assoc] at equation; omega
    by_cases one : digit=1
    · subst digit
      simp only [Nat.one_mul] at equation
      left
      by_cases missing : altered=0
      · subst altered
        simp only [Nat.zero_mul, Nat.add_zero] at equation
        have nonzero : low≠0 := by intro same; rw [same, pow_zero, repunitStep] at equation; omega
        exact Or.inl ⟨low, by omega, by omega, by omega⟩
      · have adjust : altered*10^low = (altered-1)*10^low+10^low := by
          conv_lhs => rw [show altered=(altered-1)+1 by omega]
          ring
        rw [adjust] at equation
        exact Or.inr ⟨altered-1, low, by omega, by omega, by omega, by omega⟩
    have two : 2≤digit := by omega
    right
    refine ⟨altered, low, two, dsmall, different, by omega, ?_, equation⟩
    rw [repunitTop, Nat.mul_add] at equation
    by_cases leading : low=width
    · rw [leading] at equation
      have positive : 1≤altered := by
        by_contra! small
        have upper := Nat.mul_le_mul_right (repunit width) (by omega : digit≤9)
        rw [show altered=0 by omega, Nat.zero_mul, Nat.add_zero] at equation
        omega
      have three : 3≤digit := by
        by_contra! small
        rw [show digit=2 by omega] at equation
        cases width with
        | zero => omega
        | succ w => rw [pow_succ, ← Nat.mul_assoc altered] at equation; omega
      have first := Nat.mul_le_mul_right (10^width) positive
      have second := Nat.mul_le_mul_right (repunit width) three
      omega
    · have place := Nat.pow_le_pow_right (by decide : 0<10) (by omega : low+1≤width)
      rw [pow_succ, ← repunitScale width] at place
      have remove := Nat.mul_le_mul_left digit (by omega : 10^low≤repunit width)
      have lower := Nat.mul_le_mul_right (10^width) two
      omega

theorem lowCandidate {width candidate : ℕ} (large : 1<width) (certified : candidate.Prime)
    (member : candidate ∈ candidateSet width) (low : candidate≤10^width+3*repunit width) :
    ∀ prime : ℕ, prime.Prime → (∃ digit<10, (Nat.digits 10 prime).count digit=width) →
      ∃ result : ℕ, result.Prime ∧ result ∈ candidateSet width ∧ result≤prime := by
  rintro prime isPrime ⟨digit, decimal, count⟩
  by_cases short : prime<10^(width+1)
  · rcases shortForm large isPrime decimal count short with found | ⟨_,_,_,_,_,_,cutoff,_⟩
    · exact ⟨prime,isPrime,found,le_rfl⟩
    · exact ⟨candidate,certified,member,low.trans cutoff⟩
  · exact ⟨candidate,certified,member,by have := candidateShort member; omega⟩

theorem residueFold (modulus fuel exponent base accum : ℕ) (bound : exponent<2^fuel) :
    (((List.replicate fuel ()).foldl (fun (state : ℕ × ℕ × ℕ) _ =>
      (state.1/2, state.2.1*state.2.1%modulus,
       if state.1%2=0 then state.2.2 else state.2.2*state.2.1%modulus)) (exponent,base,accum)).2.2 : ZMod modulus) =
      (accum : ZMod modulus)*(base : ZMod modulus)^exponent := by
  have castMod (value : ℕ) : ((value%modulus : ℕ) : ZMod modulus) = (value:ZMod modulus) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)
  induction fuel generalizing exponent base accum with
  | zero =>
    have empty : exponent=0 := by simpa using bound
    simp [empty]
  | succ fuel induction =>
    have smaller : exponent/2<2^fuel := by rw [pow_succ] at bound; omega
    rw [List.replicate_succ, List.foldl_cons, induction _ _ _ smaller, castMod, Nat.cast_mul]
    split_ifs with parity
    · have shape : exponent=2*(exponent/2) := by omega
      conv_rhs => rw [shape, pow_mul, pow_two]
    · rw [castMod, Nat.cast_mul]
      have shape : exponent=2*(exponent/2)+1 := by omega
      conv_rhs => rw [shape, pow_succ, pow_mul, pow_two]
      ac_rfl

theorem primeFactorListed {prime : ℕ} (isPrime : prime.Prime) (factors : List (ℕ × ℕ))
    (primes : ∀ pair ∈ factors, pair.1.Prime) (divides : prime ∣ (factors.map (fun pair => pair.1^pair.2)).prod) :
    ∃ pair ∈ factors, pair.1=prime := by
  induction factors with
  | nil => exact (isPrime.not_dvd_one divides).elim
  | cons head tail induction =>
    change prime ∣ head.1^head.2*(tail.map (fun pair => pair.1^pair.2)).prod at divides
    rcases isPrime.dvd_mul.mp divides with first | rest
    · exact ⟨head, by simp, ((Nat.prime_dvd_prime_iff_eq isPrime (primes head (by simp))).mp (isPrime.dvd_of_dvd_pow first)).symm⟩
    · obtain ⟨pair, member, equal⟩ := induction (fun pair member => primes pair (by simp [member])) rest
      exact ⟨pair, by simp [member], equal⟩

theorem certifiedPrime {number base fuel : ℕ} {factors : List (ℕ × ℕ)}
    (checked : let power (exponent : ℕ) := ((List.replicate fuel ()).foldl (fun (state : ℕ × ℕ × ℕ) _ =>
      (state.1/2,state.2.1*state.2.1%number,if state.1%2=0 then state.2.2 else state.2.2*state.2.1%number)) (exponent,base,1)).2.2
      number-1<2^fuel ∧ number-1=(factors.map (fun pair => pair.1^pair.2)).prod ∧ power (number-1)=1 ∧
      factors.all (fun pair => decide (power ((number-1)/pair.1)%number ≠ 1%number))=true)
    (primes : ∀ pair ∈ factors, pair.1.Prime) : number.Prime := by
  obtain ⟨bound, product, full, proper⟩ := checked
  simp only [List.all_eq_true, decide_eq_true_eq] at proper
  apply lucas_primality number (base:ZMod number)
  · have correct := residueFold number fuel (number-1) base 1 bound
    simpa [full] using correct.symm
  · intro prime isPrime divides equality
    rw [product] at divides
    obtain ⟨pair, member, same⟩ := primeFactorListed isPrime factors primes divides
    have forbidden := proper pair member
    rw [same] at forbidden
    have correct := residueFold number fuel ((number-1)/prime) base 1 ((Nat.div_le_self _ _).trans_lt bound)
    simp only [Nat.cast_one, one_mul] at correct
    apply forbidden
    exact (ZMod.natCast_eq_natCast_iff' _ 1 number).mp (by simpa only [Nat.cast_one] using correct.trans equality)

section DecimalCertificates

private theorem lowPrime95 : Nat.Prime 10111 := by
  apply certifiedPrime (base := 12) (fuel := 14) (factors := [(2,1), (3,1), (5,1), (337,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 337)

private theorem lowPrime96 : Nat.Prime 10513 := by
  apply certifiedPrime (base := 7) (fuel := 14) (factors := [(2,4), (3,2), (73,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 73)

private theorem lowPrime97 : Nat.Prime 10973 := by
  apply certifiedPrime (base := 2) (fuel := 14) (factors := [(2,2), (13,1), (211,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 211)

private theorem lowPrime98 : Nat.Prime 11177 := by
  apply certifiedPrime (base := 3) (fuel := 14) (factors := [(2,3), (11,1), (127,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 127)

private theorem lowPrime99 : Nat.Prime 11597 := by
  apply certifiedPrime (base := 3) (fuel := 14) (factors := [(2,2), (13,1), (223,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 223)

private theorem lowPrime100 : Nat.Prime 12109 := by
  apply certifiedPrime (base := 6) (fuel := 14) (factors := [(2,2), (3,1), (1009,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 1009)

private theorem lowPrime101 : Nat.Prime 12703 := by
  apply certifiedPrime (base := 3) (fuel := 14) (factors := [(2,1), (3,1), (29,1), (73,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 29)
  · exact (by norm_num1 : Nat.Prime 73)

private theorem lowPrime102 : Nat.Prime 15601 := by
  apply certifiedPrime (base := 23) (fuel := 14) (factors := [(2,4), (3,1), (5,2), (13,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 13)

private theorem lowPrime103 : Nat.Prime 15619 := by
  apply certifiedPrime (base := 7) (fuel := 14) (factors := [(2,1), (3,1), (19,1), (137,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 19)
  · exact (by norm_num1 : Nat.Prime 137)

private theorem lowPrime104 : Nat.Prime 16141 := by
  apply certifiedPrime (base := 6) (fuel := 14) (factors := [(2,2), (3,1), (5,1), (269,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 269)

private theorem lowPrime105 : Nat.Prime 16453 := by
  apply certifiedPrime (base := 2) (fuel := 15) (factors := [(2,2), (3,2), (457,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 457)

private theorem lowPrime106 : Nat.Prime 16921 := by
  apply certifiedPrime (base := 17) (fuel := 15) (factors := [(2,3), (3,2), (5,1), (47,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 47)

private theorem lowPrime107 : Nat.Prime 17029 := by
  apply certifiedPrime (base := 10) (fuel := 15) (factors := [(2,2), (3,2), (11,1), (43,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 43)

private theorem lowPrime108 : Nat.Prime 21649 := by
  apply certifiedPrime (base := 14) (fuel := 15) (factors := [(2,4), (3,1), (11,1), (41,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 41)

private theorem lowPrime109 : Nat.Prime 26183 := by
  apply certifiedPrime (base := 5) (fuel := 15) (factors := [(2,1), (13,1), (19,1), (53,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 19)
  · exact (by norm_num1 : Nat.Prime 53)

private theorem lowPrime110 : Nat.Prime 27793 := by
  apply certifiedPrime (base := 5) (fuel := 15) (factors := [(2,4), (3,2), (193,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 193)

private theorem lowPrime111 : Nat.Prime 27961 := by
  apply certifiedPrime (base := 13) (fuel := 15) (factors := [(2,3), (3,1), (5,1), (233,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 233)

private theorem lowPrime112 : Nat.Prime 28753 := by
  apply certifiedPrime (base := 10) (fuel := 15) (factors := [(2,4), (3,1), (599,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 599)

private theorem lowPrime113 : Nat.Prime 30559 := by
  apply certifiedPrime (base := 7) (fuel := 15) (factors := [(2,1), (3,1), (11,1), (463,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 463)

private theorem lowPrime114 : Nat.Prime 33923 := by
  apply certifiedPrime (base := 2) (fuel := 16) (factors := [(2,1), (7,1), (2423,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 2423)

private theorem lowPrime115 : Nat.Prime 38977 := by
  apply certifiedPrime (base := 5) (fuel := 16) (factors := [(2,6), (3,1), (7,1), (29,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 29)

private theorem lowPrime116 : Nat.Prime 45979 := by
  apply certifiedPrime (base := 2) (fuel := 16) (factors := [(2,1), (3,1), (79,1), (97,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 79)
  · exact (by norm_num1 : Nat.Prime 97)

private theorem lowPrime117 : Nat.Prime 46271 := by
  apply certifiedPrime (base := 7) (fuel := 16) (factors := [(2,1), (5,1), (7,1), (661,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 661)

private theorem lowPrime118 : Nat.Prime 46601 := by
  apply certifiedPrime (base := 3) (fuel := 16) (factors := [(2,3), (5,2), (233,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 233)

private theorem lowPrime119 : Nat.Prime 52579 := by
  apply certifiedPrime (base := 2) (fuel := 16) (factors := [(2,1), (3,2), (23,1), (127,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 23)
  · exact (by norm_num1 : Nat.Prime 127)

private theorem lowPrime120 : Nat.Prime 57271 := by
  apply certifiedPrime (base := 3) (fuel := 16) (factors := [(2,1), (3,1), (5,1), (23,1), (83,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 23)
  · exact (by norm_num1 : Nat.Prime 83)

private theorem lowPrime121 : Nat.Prime 60719 := by
  apply certifiedPrime (base := 7) (fuel := 16) (factors := [(2,1), (7,1), (4337,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 4337)

private theorem lowPrime122 : Nat.Prime 64553 := by
  apply certifiedPrime (base := 3) (fuel := 16) (factors := [(2,3), (8069,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 8069)

private theorem lowPrime123 : Nat.Prime 79939 := by
  apply certifiedPrime (base := 3) (fuel := 17) (factors := [(2,1), (3,2), (4441,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 4441)

private theorem lowPrime124 : Nat.Prime 89417 := by
  apply certifiedPrime (base := 3) (fuel := 17) (factors := [(2,3), (11177,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact lowPrime98

private theorem lowPrime125 : Nat.Prime 101111 := by
  apply certifiedPrime (base := 17) (fuel := 17) (factors := [(2,1), (5,1), (10111,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime95

private theorem lowPrime126 : Nat.Prime 110063 := by
  apply certifiedPrime (base := 5) (fuel := 17) (factors := [(2,1), (113,1), (487,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 113)
  · exact (by norm_num1 : Nat.Prime 487)

private theorem lowPrime127 : Nat.Prime 167597 := by
  apply certifiedPrime (base := 2) (fuel := 18) (factors := [(2,2), (11,1), (13,1), (293,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 293)

private theorem lowPrime128 : Nat.Prime 169471 := by
  apply certifiedPrime (base := 3) (fuel := 18) (factors := [(2,1), (3,2), (5,1), (7,1), (269,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 269)

private theorem lowPrime129 : Nat.Prime 180629 := by
  apply certifiedPrime (base := 2) (fuel := 18) (factors := [(2,2), (7,1), (6451,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 6451)

private theorem lowPrime130 : Nat.Prime 237791 := by
  apply certifiedPrime (base := 7) (fuel := 18) (factors := [(2,1), (5,1), (7,1), (43,1), (79,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 43)
  · exact (by norm_num1 : Nat.Prime 79)

private theorem lowPrime131 : Nat.Prime 251429 := by
  apply certifiedPrime (base := 2) (fuel := 18) (factors := [(2,2), (239,1), (263,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 239)
  · exact (by norm_num1 : Nat.Prime 263)

private theorem lowPrime132 : Nat.Prime 262331 := by
  apply certifiedPrime (base := 6) (fuel := 19) (factors := [(2,1), (5,1), (37,1), (709,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact (by norm_num1 : Nat.Prime 709)

private theorem lowPrime133 : Nat.Prime 282413 := by
  apply certifiedPrime (base := 2) (fuel := 19) (factors := [(2,2), (13,1), (5431,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 5431)

private theorem lowPrime134 : Nat.Prime 333667 := by
  apply certifiedPrime (base := 2) (fuel := 19) (factors := [(2,1), (3,3), (37,1), (167,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact (by norm_num1 : Nat.Prime 167)

private theorem lowPrime135 : Nat.Prime 343627 := by
  apply certifiedPrime (base := 2) (fuel := 19) (factors := [(2,1), (3,1), (57271,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime120

private theorem lowPrime136 : Nat.Prime 361967 := by
  apply certifiedPrime (base := 5) (fuel := 19) (factors := [(2,1), (11,1), (16453,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact lowPrime105

private theorem lowPrime137 : Nat.Prime 485753 := by
  apply certifiedPrime (base := 3) (fuel := 19) (factors := [(2,3), (60719,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact lowPrime121

private theorem lowPrime138 : Nat.Prime 513239 := by
  apply certifiedPrime (base := 11) (fuel := 19) (factors := [(2,1), (11,1), (41,1), (569,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 41)
  · exact (by norm_num1 : Nat.Prime 569)

private theorem lowPrime139 : Nat.Prime 649063 := by
  apply certifiedPrime (base := 3) (fuel := 20) (factors := [(2,1), (3,2), (107,1), (337,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 107)
  · exact (by norm_num1 : Nat.Prime 337)

private theorem lowPrime140 : Nat.Prime 862067 := by
  apply certifiedPrime (base := 2) (fuel := 20) (factors := [(2,1), (41,1), (10513,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 41)
  · exact lowPrime96

private theorem lowPrime141 : Nat.Prime 1111151 := by
  apply certifiedPrime (base := 13) (fuel := 21) (factors := [(2,1), (5,2), (71,1), (313,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 71)
  · exact (by norm_num1 : Nat.Prime 313)

private theorem lowPrime142 : Nat.Prime 1624417 := by
  apply certifiedPrime (base := 5) (fuel := 21) (factors := [(2,5), (3,1), (16921,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime106

private theorem lowPrime143 : Nat.Prime 2880131 := by
  apply certifiedPrime (base := 2) (fuel := 22) (factors := [(2,1), (5,1), (11,1), (26183,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact lowPrime109

private theorem lowPrime144 : Nat.Prime 2906161 := by
  apply certifiedPrime (base := 7) (fuel := 22) (factors := [(2,4), (3,1), (5,1), (12109,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime100

private theorem lowPrime145 : Nat.Prime 4274299 := by
  apply certifiedPrime (base := 10) (fuel := 23) (factors := [(2,1), (3,2), (7,1), (33923,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact lowPrime114

private theorem lowPrime146 : Nat.Prime 11110111 := by
  apply certifiedPrime (base := 3) (fuel := 24) (factors := [(2,1), (3,1), (5,1), (11,1), (131,1), (257,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 131)
  · exact (by norm_num1 : Nat.Prime 257)

private theorem lowPrime147 : Nat.Prime 12426173 := by
  apply certifiedPrime (base := 2) (fuel := 24) (factors := [(2,2), (11,1), (282413,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact lowPrime133

private theorem lowPrime148 : Nat.Prime 41540033 := by
  apply certifiedPrime (base := 3) (fuel := 26) (factors := [(2,6), (649063,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact lowPrime139

private theorem lowPrime149 : Nat.Prime 77384869 := by
  apply certifiedPrime (base := 2) (fuel := 27) (factors := [(2,2), (3,1), (11,1), (313,1), (1873,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 313)
  · exact (by norm_num1 : Nat.Prime 1873)

private theorem lowPrime150 : Nat.Prime 101111111 := by
  apply certifiedPrime (base := 17) (fuel := 27) (factors := [(2,1), (5,1), (29,1), (151,1), (2309,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 29)
  · exact (by norm_num1 : Nat.Prime 151)
  · exact (by norm_num1 : Nat.Prime 2309)

private theorem lowPrime151 : Nat.Prime 146229761 := by
  apply certifiedPrime (base := 3) (fuel := 28) (factors := [(2,9), (5,1), (239,2)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 239)

private theorem lowPrime152 : Nat.Prime 221024161 := by
  apply certifiedPrime (base := 11) (fuel := 28) (factors := [(2,5), (3,3), (5,1), (7,1), (7309,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 7309)

private theorem lowPrime153 : Nat.Prime 254597033 := by
  apply certifiedPrime (base := 3) (fuel := 28) (factors := [(2,3), (17,1), (29,1), (64553,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 17)
  · exact (by norm_num1 : Nat.Prime 29)
  · exact lowPrime122

private theorem lowPrime154 : Nat.Prime 261597569 := by
  apply certifiedPrime (base := 3) (fuel := 28) (factors := [(2,7), (131,1), (15601,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 131)
  · exact lowPrime102

private theorem lowPrime155 : Nat.Prime 292459523 := by
  apply certifiedPrime (base := 2) (fuel := 29) (factors := [(2,1), (146229761,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact lowPrime151

private theorem lowPrime156 : Nat.Prime 462962963 := by
  apply certifiedPrime (base := 5) (fuel := 29) (factors := [(2,1), (7,1), (11,1), (751,1), (4003,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 751)
  · exact (by norm_num1 : Nat.Prime 4003)

private theorem lowPrime157 : Nat.Prime 620160461 := by
  apply certifiedPrime (base := 2) (fuel := 30) (factors := [(2,2), (5,1), (2441,1), (12703,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 2441)
  · exact lowPrime101

private theorem lowPrime158 : Nat.Prime 1043561383 := by
  apply certifiedPrime (base := 3) (fuel := 30) (factors := [(2,1), (3,1), (23,1), (263,1), (28753,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 23)
  · exact (by norm_num1 : Nat.Prime 263)
  · exact lowPrime112

private theorem lowPrime159 : Nat.Prime 1058313049 := by
  apply certifiedPrime (base := 7) (fuel := 30) (factors := [(2,3), (3,1), (13,1), (919,1), (3691,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 919)
  · exact (by norm_num1 : Nat.Prime 3691)

private theorem lowPrime160 : Nat.Prime 1111111121 := by
  apply certifiedPrime (base := 11) (fuel := 31) (factors := [(2,4), (5,1), (7,1), (109,2), (167,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 109)
  · exact (by norm_num1 : Nat.Prime 167)

private theorem lowPrime161 : Nat.Prime 1137157603 := by
  apply certifiedPrime (base := 3) (fuel := 31) (factors := [(2,1), (3,1), (7,2), (83,1), (46601,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 83)
  · exact lowPrime118

private theorem lowPrime162 : Nat.Prime 1155792221 := by
  apply certifiedPrime (base := 3) (fuel := 31) (factors := [(2,2), (5,1), (11,1), (31,1), (169471,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 31)
  · exact lowPrime128

private theorem lowPrime163 : Nat.Prime 1372737979 := by
  apply certifiedPrime (base := 2) (fuel := 31) (factors := [(2,1), (3,2), (157,1), (485753,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 157)
  · exact lowPrime137

private theorem lowPrime164 : Nat.Prime 2444774557 := by
  apply certifiedPrime (base := 2) (fuel := 32) (factors := [(2,2), (3,1), (7,1), (17,1), (37,1), (46271,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 17)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact lowPrime117

private theorem lowPrime165 : Nat.Prime 5417411561 := by
  apply certifiedPrime (base := 3) (fuel := 33) (factors := [(2,3), (5,1), (11,1), (443,1), (27793,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 443)
  · exact lowPrime110

private theorem lowPrime166 : Nat.Prime 7530510461 := by
  apply certifiedPrime (base := 2) (fuel := 33) (factors := [(2,2), (5,1), (11,1), (311,1), (110063,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 311)
  · exact lowPrime126

private theorem lowPrime167 : Nat.Prime 11111111113 := by
  apply certifiedPrime (base := 5) (fuel := 34) (factors := [(2,3), (3,1), (462962963,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime156

private theorem lowPrime168 : Nat.Prime 12094507153 := by
  apply certifiedPrime (base := 5) (fuel := 34) (factors := [(2,4), (3,2), (7,1), (13,1), (19,1), (31,1), (1567,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 19)
  · exact (by norm_num1 : Nat.Prime 31)
  · exact (by norm_num1 : Nat.Prime 1567)

private theorem lowPrime169 : Nat.Prime 35132730527 := by
  apply certifiedPrime (base := 5) (fuel := 36) (factors := [(2,1), (227,1), (77384869,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 227)
  · exact lowPrime149

private theorem lowPrime170 : Nat.Prime 99661689493 := by
  apply certifiedPrime (base := 2) (fuel := 37) (factors := [(2,2), (3,1), (45979,1), (180629,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime116
  · exact lowPrime129

private theorem lowPrime171 : Nat.Prime 101111111111 := by
  apply certifiedPrime (base := 17) (fuel := 37) (factors := [(2,1), (5,1), (101,1), (421,1), (237791,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 101)
  · exact (by norm_num1 : Nat.Prime 421)
  · exact lowPrime130

private theorem lowPrime172 : Nat.Prime 152564573173 := by
  apply certifiedPrime (base := 2) (fuel := 38) (factors := [(2,2), (3,1), (11,1), (1155792221,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact lowPrime162

private theorem lowPrime173 : Nat.Prime 227639380841 := by
  apply certifiedPrime (base := 3) (fuel := 38) (factors := [(2,3), (5,1), (137,1), (41540033,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 137)
  · exact lowPrime148

private theorem lowPrime174 : Nat.Prime 460726834553 := by
  apply certifiedPrime (base := 3) (fuel := 39) (factors := [(2,3), (343627,1), (167597,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact lowPrime135
  · exact lowPrime127

private theorem lowPrime175 : Nat.Prime 921453669107 := by
  apply certifiedPrime (base := 2) (fuel := 40) (factors := [(2,1), (460726834553,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact lowPrime174

private theorem lowPrime176 : Nat.Prime 1111111118111 := by
  apply certifiedPrime (base := 7) (fuel := 41) (factors := [(2,1), (5,1), (7,1), (1709,1), (1879,1), (4943,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 1709)
  · exact (by norm_num1 : Nat.Prime 1879)
  · exact (by norm_num1 : Nat.Prime 4943)

private theorem lowPrime177 : Nat.Prime 4307451983693 := by
  apply certifiedPrime (base := 2) (fuel := 42) (factors := [(2,2), (11,1), (13,1), (7530510461,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact lowPrime166

private theorem lowPrime178 : Nat.Prime 6193793761249 := by
  apply certifiedPrime (base := 7) (fuel := 43) (factors := [(2,5), (3,1), (47,1), (1372737979,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 47)
  · exact lowPrime163

private theorem lowPrime179 : Nat.Prime 11111111111411 := by
  apply certifiedPrime (base := 6) (fuel := 44) (factors := [(2,1), (5,1), (89417,1), (12426173,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime124
  · exact lowPrime147

private theorem lowPrime180 : Nat.Prime 20286739273987 := by
  apply certifiedPrime (base := 2) (fuel := 45) (factors := [(2,1), (3,2), (461,1), (2444774557,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 461)
  · exact lowPrime164

private theorem lowPrime181 : Nat.Prime 111111111116111 := by
  apply certifiedPrime (base := 7) (fuel := 47) (factors := [(2,1), (5,1), (7,1), (293,1), (5417411561,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 293)
  · exact lowPrime165

private theorem lowPrime182 : Nat.Prime 111488287702483 := by
  apply certifiedPrime (base := 3) (fuel := 47) (factors := [(2,1), (3,2), (6193793761249,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime178

private theorem lowPrime183 : Nat.Prime 1111111111111181 := by
  apply certifiedPrime (base := 2) (fuel := 50) (factors := [(2,2), (5,1), (9013,1), (17029,1), (361967,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 9013)
  · exact lowPrime107
  · exact lowPrime136

private theorem lowPrime184 : Nat.Prime 1333333333333333 := by
  apply certifiedPrime (base := 5) (fuel := 51) (factors := [(2,2), (3,2), (31,1), (37,1), (41,1), (271,1), (2906161,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 31)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact (by norm_num1 : Nat.Prime 41)
  · exact (by norm_num1 : Nat.Prime 271)
  · exact lowPrime144

private theorem lowPrime185 : Nat.Prime 5397718984551967 := by
  apply certifiedPrime (base := 5) (fuel := 53) (factors := [(2,1), (3,1), (862067,1), (1043561383,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime140
  · exact lowPrime158

private theorem lowPrime186 : Nat.Prime 10207674323697743 := by
  apply certifiedPrime (base := 5) (fuel := 54) (factors := [(2,1), (53,1), (2741,1), (35132730527,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 53)
  · exact (by norm_num1 : Nat.Prime 2741)
  · exact lowPrime169

private theorem lowPrime187 : Nat.Prime 11111111101111111 := by
  apply certifiedPrime (base := 3) (fuel := 54) (factors := [(2,1), (3,1), (5,1), (37,1), (16141,1), (620160461,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact lowPrime104
  · exact lowPrime157

private theorem lowPrime188 : Nat.Prime 101111111111111111 := by
  apply certifiedPrime (base := 17) (fuel := 57) (factors := [(2,1), (5,1), (10973,1), (921453669107,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime97
  · exact lowPrime175

private theorem lowPrime189 : Nat.Prime 337632573671485879 := by
  apply certifiedPrime (base := 6) (fuel := 59) (factors := [(2,1), (3,1), (221024161,1), (254597033,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact lowPrime152
  · exact lowPrime153

private theorem lowPrime190 : Nat.Prime 1111111111111111111 := by
  apply certifiedPrime (base := 3) (fuel := 60) (factors := [(2,1), (3,2), (5,1), (7,1), (11,1), (13,1), (19,1), (37,1), (333667,1), (52579,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 19)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact lowPrime134
  · exact lowPrime119

private theorem lowPrime191 : Nat.Prime 1111111111111111171 := by
  apply certifiedPrime (base := 2) (fuel := 60) (factors := [(2,1), (3,1), (5,1), (17,1), (29,1), (67,1), (262331,1), (4274299,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 17)
  · exact (by norm_num1 : Nat.Prime 29)
  · exact (by norm_num1 : Nat.Prime 67)
  · exact lowPrime132
  · exact lowPrime145

private theorem lowPrime192 : Nat.Prime 2710027100271002711 := by
  apply certifiedPrime (base := 11) (fuel := 62) (factors := [(2,1), (5,1), (11,1), (101,1), (271,1), (3541,1), (9091,1), (27961,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 101)
  · exact (by norm_num1 : Nat.Prime 271)
  · exact (by norm_num1 : Nat.Prime 3541)
  · exact (by norm_num1 : Nat.Prime 9091)
  · exact lowPrime111

private theorem lowPrime193 : Nat.Prime 32569836352786568879 := by
  apply certifiedPrime (base := 7) (fuel := 65) (factors := [(2,1), (7,1), (431,1), (5397718984551967,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 431)
  · exact lowPrime185

private theorem lowPrime194 : Nat.Prime 111111111111111119111 := by
  apply certifiedPrime (base := 11) (fuel := 67) (factors := [(2,1), (5,1), (8093,1), (8999,1), (152564573173,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 8093)
  · exact (by norm_num1 : Nat.Prime 8999)
  · exact lowPrime172

private theorem lowPrime195 : Nat.Prime 1111111111111111111511 := by
  apply certifiedPrime (base := 11) (fuel := 70) (factors := [(2,1), (5,1), (41,1), (2710027100271002711,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 41)
  · exact lowPrime192

private theorem lowPrime196 : Nat.Prime 11111111111111111111111 := by
  apply certifiedPrime (base := 11) (fuel := 74) (factors := [(2,1), (5,1), (11,2), (23,1), (4093,1), (8779,1), (21649,1), (513239,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 23)
  · exact (by norm_num1 : Nat.Prime 4093)
  · exact (by norm_num1 : Nat.Prime 8779)
  · exact lowPrime108
  · exact lowPrime138

private theorem lowPrime197 : Nat.Prime 11111111111111111111117 := by
  apply certifiedPrime (base := 2) (fuel := 74) (factors := [(2,2), (7,1), (109,1), (11597,1), (15619,1), (79939,1), (251429,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 109)
  · exact lowPrime99
  · exact lowPrime103
  · exact lowPrime123
  · exact lowPrime131

private theorem lowPrime198 : Nat.Prime 105920982946721745577799 := by
  apply certifiedPrime (base := 13) (fuel := 77) (factors := [(2,1), (47,1), (261597569,1), (4307451983693,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 47)
  · exact lowPrime154
  · exact lowPrime177

private theorem lowPrime199 : Nat.Prime 363592104162803465791129 := by
  apply certifiedPrime (base := 11) (fuel := 79) (factors := [(2,3), (3,1), (7,1), (3301,1), (2880131,1), (227639380841,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 3301)
  · exact lowPrime143
  · exact lowPrime173

private theorem lowPrime200 : Nat.Prime 1111111111111111111118111 := by
  apply certifiedPrime (base := 11) (fuel := 80) (factors := [(2,1), (5,1), (7,1), (29,1), (4651,1), (5801,1), (20286739273987,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 29)
  · exact (by norm_num1 : Nat.Prime 4651)
  · exact (by norm_num1 : Nat.Prime 5801)
  · exact lowPrime180

private theorem lowPrime201 : Nat.Prime 7260403595671318333992941 := by
  apply certifiedPrime (base := 2) (fuel := 83) (factors := [(2,2), (5,1), (7,1), (269,1), (571,1), (337632573671485879,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 269)
  · exact (by norm_num1 : Nat.Prime 571)
  · exact lowPrime189

private theorem lowPrime202 : Nat.Prime 11111111111101111111111111 := by
  apply certifiedPrime (base := 3) (fuel := 84) (factors := [(2,1), (3,1), (5,1), (7,1), (11,2), (13,1), (37,1), (101,1), (859,1), (9901,1), (1058313049,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact (by norm_num1 : Nat.Prime 101)
  · exact (by norm_num1 : Nat.Prime 859)
  · exact (by norm_num1 : Nat.Prime 9901)
  · exact lowPrime159

private theorem lowPrime203 : Nat.Prime 111111111111111111111111191 := by
  apply certifiedPrime (base := 7) (fuel := 87) (factors := [(2,1), (5,1), (99661689493,1), (111488287702483,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime170
  · exact lowPrime182

private theorem lowPrime204 : Nat.Prime 1111111111111111111111111511 := by
  apply certifiedPrime (base := 11) (fuel := 90) (factors := [(2,1), (5,1), (1049,1), (105920982946721745577799,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 1049)
  · exact lowPrime198

private theorem lowPrime205 : Nat.Prime 11111111111111111111111011111 := by
  apply certifiedPrime (base := 6) (fuel := 94) (factors := [(2,1), (3,2), (5,1), (12094507153,1), (10207674323697743,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime168
  · exact lowPrime186

private theorem lowPrime206 : Nat.Prime 111110111111111111111111111111 := by
  apply certifiedPrime (base := 29) (fuel := 97) (factors := [(2,1), (5,1), (30559,1), (363592104162803465791129,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime113
  · exact lowPrime199

private theorem lowPrime207 : Nat.Prime 1111111111111111111111141111111 := by
  apply certifiedPrime (base := 3) (fuel := 100) (factors := [(2,1), (3,1), (5,1), (1137157603,1), (32569836352786568879,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact lowPrime161
  · exact lowPrime193

private theorem lowPrime208 : Nat.Prime 11111101111111111111111111111111 := by
  apply certifiedPrime (base := 7) (fuel := 104) (factors := [(2,1), (3,1), (5,1), (7,2), (11,1), (13,1), (37,1), (179,1), (431,1), (38977,1), (1624417,1), (292459523,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 3)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 7)
  · exact (by norm_num1 : Nat.Prime 11)
  · exact (by norm_num1 : Nat.Prime 13)
  · exact (by norm_num1 : Nat.Prime 37)
  · exact (by norm_num1 : Nat.Prime 179)
  · exact (by norm_num1 : Nat.Prime 431)
  · exact lowPrime115
  · exact lowPrime142
  · exact lowPrime155

private theorem lowPrime209 : Nat.Prime 111111111111111111101111111111111 := by
  apply certifiedPrime (base := 17) (fuel := 107) (factors := [(2,1), (5,1), (761,1), (2011,1), (7260403595671318333992941,1)]) (by decide +kernel)
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num1 : Nat.Prime 2)
  · exact (by norm_num1 : Nat.Prime 5)
  · exact (by norm_num1 : Nat.Prime 761)
  · exact (by norm_num1 : Nat.Prime 2011)
  · exact lowPrime201

set_option maxRecDepth 8192 in
theorem certifiedWindow {width : ℕ} (large : 1<width) (small : width≤32) :
    ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet width ∧ candidate≤10^width+3*repunit width := by
  interval_cases width
  · exact ⟨11, by norm_num1, Or.inl ⟨2, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1117, by norm_num1, Or.inr ⟨6, 0, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨10111, lowPrime95, Or.inl ⟨3, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨101111, lowPrime125, Or.inl ⟨4, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111151, lowPrime141, Or.inr ⟨4, 1, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11110111, lowPrime146, Or.inl ⟨3, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨101111111, lowPrime150, Or.inl ⟨7, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111121, lowPrime160, Or.inr ⟨1, 1, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111113, lowPrime167, Or.inr ⟨2, 0, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨101111111111, lowPrime171, Or.inl ⟨10, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111118111, lowPrime176, Or.inr ⟨7, 3, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111111411, lowPrime179, Or.inr ⟨3, 2, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨111111111116111, lowPrime181, Or.inr ⟨5, 3, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111181, lowPrime183, Or.inr ⟨7, 1, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111101111111, lowPrime187, Or.inl ⟨7, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨101111111111111111, lowPrime188, Or.inl ⟨16, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111111171, lowPrime191, Or.inr ⟨6, 1, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111111111, lowPrime190, Or.inl ⟨19, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨111111111111111119111, lowPrime194, Or.inr ⟨8, 3, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111111111511, lowPrime195, Or.inr ⟨4, 2, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111111111111111117, lowPrime197, Or.inr ⟨6, 0, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111111111111111111, lowPrime196, Or.inl ⟨23, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111111111118111, lowPrime200, Or.inr ⟨7, 3, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111111101111111111111, lowPrime202, Or.inl ⟨13, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨111111111111111111111111191, lowPrime203, Or.inr ⟨8, 1, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111111111111111511, lowPrime204, Or.inr ⟨4, 2, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111111111111111111111011111, lowPrime205, Or.inl ⟨5, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨111110111111111111111111111111, lowPrime206, Or.inl ⟨24, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨1111111111111111111111141111111, lowPrime207, Or.inr ⟨3, 7, by decide, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨11111101111111111111111111111111, lowPrime208, Or.inl ⟨25, by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨111111111111111111101111111111111, lowPrime209, Or.inl ⟨13, by decide, by decide, by decide⟩, by decide⟩

theorem sharpCutoff : (1333333333333333:ℕ).Prime ∧ (Nat.digits 10 1333333333333333).count 3=15 ∧
    10^15+3*repunit 15=1333333333333333 ∧ 1333333333333333 ∉ candidateSet 15 := by
  refine ⟨lowPrime184, by decide +kernel, by decide, ?_⟩
  rintro (⟨place, _, limit, equal⟩ | ⟨inc, place, _, small, limit, equal⟩)
  · have check : ∀ place : Fin 16, 1333333333333333 ≠ repunit 16 - 10^place.val := by decide +kernel
    exact check ⟨place, by omega⟩ equal
  · have check : ∀ inc : Fin 9, ∀ place : Fin 16, 1333333333333333 ≠ repunit 16 + inc.val*10^place.val := by decide +kernel
    exact check ⟨inc, by omega⟩ ⟨place, by omega⟩ equal

end DecimalCertificates

theorem comparisonThrough32 {width : ℕ} (large : 1<width) (small : width≤32) :
    ∀ prime : ℕ, prime.Prime → (∃ digit<10, (Nat.digits 10 prime).count digit=width) →
      ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet width ∧ candidate≤prime := by
  obtain ⟨candidate, isPrime, member, cutoff⟩ := certifiedWindow large small
  exact lowCandidate large isPrime member cutoff

theorem outsiderCount {width prime digit altered place : ℕ} (two : 2≤digit) (decimal : digit<10)
    (small : altered<10) (different : altered≠digit) (inside : place≤width) (size : 10^width≤prime)
    (equation : prime+digit*10^place=digit*repunit (width+1)+altered*10^place) :
    (Nat.digits 10 prime).count digit = width := by
  let high := width-place
  have span : place+high=width := by dsimp [high]; omega
  let digits := List.replicate place digit ++ altered :: List.replicate high digit
  have value : Nat.ofDigits 10 digits=prime := by
    have decoded := changedValue place high digit altered
    rw [span] at decoded
    dsimp [digits]; omega
  have legal (entry) (member : entry ∈ digits) : entry<10 := by
    rcases List.mem_append.mp member with left | right
    · simpa [List.eq_of_mem_replicate left] using decimal
    · rcases List.mem_cons.mp right with same | tail
      · simpa [same] using small
      · simpa [List.eq_of_mem_replicate tail] using decimal
  have last (nonempty : digits≠[]) : digits.getLast nonempty ≠ 0 := by
    dsimp [digits]
    rw [List.getLast_append_right (by simp)]
    cases count : high with
    | zero =>
      have placeEq : place=width := by omega
      have nonzero : altered≠0 := by
        intro missing
        have upper := Nat.mul_le_mul_right (repunit width) (by omega : digit≤9)
        have scale := repunitScale width
        rw [placeEq, repunitTop, Nat.mul_add, missing, Nat.zero_mul, Nat.add_zero] at equation
        omega
      simpa using nonzero
    | succ remaining =>
      have nonemptyTail : List.replicate (remaining+1) digit ≠ [] := by simp
      rw [List.getLast_cons nonemptyTail, List.getLast_replicate nonemptyTail]
      omega
  have canonical := Nat.digits_ofDigits 10 (by decide) digits legal last
  rw [value] at canonical
  rw [canonical]
  simp [digits, different, span]

theorem necessary (original : OMA.R_oeis_a084673_R1.H2) : H1 ∧ H2 := by
  constructor
  · rintro width large ⟨prime,digit,isPrime,decimal,count,_⟩
    obtain ⟨candidate, verified, member, _⟩ := original width (by omega) prime isPrime ⟨digit,decimal,count⟩
    exact ⟨candidate,verified,member⟩
  · intro width large _ digit altered place prime two decimal small different inside isPrime size _ equation
    exact original width (by omega) prime isPrime ⟨digit,decimal,outsiderCount two decimal small different inside (by omega) equation⟩

theorem main : H1 → H2 → OMA.R_oeis_a084673_R1.H2 := by
  intro existence race width large prime isPrime repeated
  by_cases small : width≤32
  · exact comparisonThrough32 large small prime isPrime repeated
  have beyond : 32<width := by omega
  by_cases low : ∃ candidate : ℕ, candidate.Prime ∧ candidate∈candidateSet width ∧ candidate≤10^width+3*repunit width
  · obtain ⟨candidate, certified, member, cutoff⟩ := low
    exact lowCandidate large certified member cutoff prime isPrime repeated
  obtain ⟨digit, decimal, count⟩ := repeated
  by_cases short : prime<10^(width+1)
  · rcases shortForm large isPrime decimal count short with member | ⟨altered,place,two,small,different,inside,cutoff,equation⟩
    · exact ⟨prime, isPrime, member, le_rfl⟩
    · exact race width beyond low digit altered place prime two decimal small different inside isPrime cutoff short equation
  · obtain ⟨candidate, verified, member⟩ := existence width beyond ⟨prime,digit,isPrime,decimal,count,by omega⟩
    exact ⟨candidate, verified, member, by have := candidateShort member; omega⟩

theorem exactReduction : OMA.R_oeis_a084673_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun hypotheses => main hypotheses.1 hypotheses.2⟩

end OMA.R_oeis_a084673_R1_H2_R1
