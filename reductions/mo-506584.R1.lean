import OMAStatements.S_mo_506584

namespace OMA.R_mo_506584_R1

open OMA.S_mo_506584

def H1 : Prop := ∀ (size : ℕ) (shape : Nat.Partition size) (weight : ℕ → ℕ) (first second : ℕ),
  first < size → second < size →
  kostka shape (fun index => if index = first then weight second else if index = second then weight first else weight index) =
    kostka shape weight

open Classical in
def H2 : Prop := ∀ (size : ℕ) (threshold : Nat.Partition size) (weight : ℕ → ℕ) (receiver : ℕ),
  receiver + 1 < size → 0 < weight (receiver + 1) → weight (receiver + 1) ≤ weight receiver →
  let shifted := fun index : ℕ => if index = receiver then weight index + 1
    else if index = receiver + 1 then weight index - 1 else weight index
  let mass := fun content : ℕ → ℕ => ∑ shape ∈ Finset.univ.filter (fun shape : Nat.Partition size => Dom shape threshold),
    numSYT shape * kostka shape content
  weight (receiver + 1) * mass weight ≤ (weight receiver + 1) * mass shifted

theorem main : H1 → H2 → type_of% @OMA.S_mo_506584.main := by
  classical
  let exchange (weight : ℕ → ℕ) (first second index : ℕ) : ℕ :=
    if index = first then weight second else if index = second then weight first else weight index
  let shiftBox (weight : ℕ → ℕ) (receiver donor index : ℕ) : ℕ :=
    if index = receiver then weight index + 1 else if index = donor then weight index - 1 else weight index
  let mass {size : ℕ} (threshold : Nat.Partition size) (weight : ℕ → ℕ) : ℕ :=
    ∑ shape ∈ Finset.univ.filter (fun shape : Nat.Partition size => Dom shape threshold), numSYT shape * kostka shape weight
  let initialSum (weight : ℕ → ℕ) (stop : ℕ) : ℕ := ∑ index ∈ Finset.range stop, weight index
  let factorProduct (weight : ℕ → ℕ) (size : ℕ) : ℕ := ∏ index ∈ Finset.range size, (weight index).factorial

  have positiveCard (parts : Multiset ℕ) (positive : ∀ part ∈ parts, 0 < part) :
      parts.card ≤ parts.sum := by
    induction parts using Multiset.induction_on with
    | empty => simp
    | cons part rest previous =>
      have smaller := previous (fun entry mem => positive entry (Multiset.mem_cons_of_mem mem))
      have pos := positive part (Multiset.mem_cons_self _ _)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega

  have columnBound {size : ℕ} (shape : Nat.Partition size) (level : ℕ) :
      (shape.parts.filter (fun part => level ≤ part)).card ≤ size := by
    apply (Multiset.card_le_card (Multiset.filter_le _ _)).trans
    simpa only [shape.parts_sum] using positiveCard shape.parts (fun _ member => shape.parts_pos member)

  have rowEnds {size : ℕ} (shape : Nat.Partition size) {index : ℕ} (past : size ≤ index) :
      row shape index = 0 := by
    unfold row
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro level member
    have high := (Finset.mem_filter.mp member).2
    have bound := columnBound shape level
    omega

  have rowDecreases {size : ℕ} (shape : Nat.Partition size) : Antitone (row shape) := by
    intro earlier later order
    apply Finset.card_le_card
    intro level member
    obtain ⟨range, high⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨range, lt_of_le_of_lt order high⟩

  have countFlag (s : Finset ℕ) (predicate : ℕ → Prop) [DecidablePred predicate] :
      (∑ index ∈ s, if predicate index then (1 : ℕ) else 0) = (s.filter predicate).card :=
    Finset.sum_boole (R := ℕ) predicate s

  have columnTotal (size : ℕ) (parts : Multiset ℕ) (bounded : ∀ part ∈ parts, part ≤ size) :
      ∑ level ∈ Finset.Icc 1 size, (parts.filter (fun part => level ≤ part)).card = parts.sum := by
    induction parts using Multiset.induction_on with
    | empty => simp
    | cons part rest previous =>
      have upper := bounded part (Multiset.mem_cons_self _ _)
      have smaller := previous (fun entry mem => bounded entry (Multiset.mem_cons_of_mem mem))
      have levels : (Finset.Icc 1 size).filter (fun level => level ≤ part) = Finset.Icc 1 part := by
        ext level; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc
        _ = ∑ level ∈ Finset.Icc 1 size, ((rest.filter (fun entry => level ≤ entry)).card +
            (if level ≤ part then 1 else 0)) := by
              apply Finset.sum_congr rfl; intro level _
              by_cases here : level ≤ part <;> simp [here]
        _ = _ := by
          rw [Finset.sum_add_distrib, smaller, countFlag, levels, Nat.card_Icc, Multiset.sum_cons]
          omega

  have rowTotal {size : ℕ} (shape : Nat.Partition size) : initialSum (row shape) size = size := by
    unfold initialSum row
    simp_rw [← countFlag]
    rw [Finset.sum_comm]
    calc
      _ = ∑ level ∈ Finset.Icc 1 size, (shape.parts.filter (fun part => level ≤ part)).card := by
        apply Finset.sum_congr rfl; intro level _
        rw [countFlag]
        have bound := columnBound shape level
        have eqRange : (Finset.range size).filter (fun index => index <
            (shape.parts.filter (fun part => level ≤ part)).card) =
            Finset.range (shape.parts.filter (fun part => level ≤ part)).card := by
          ext index; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [eqRange, Finset.card_range]
      _ = size := (columnTotal size shape.parts (fun _ mem => Nat.Partition.le_of_mem_parts mem)).trans shape.parts_sum

  have massExchange (symmetry : H1) {size first second : ℕ} (threshold : Nat.Partition size)
      (weight : ℕ → ℕ) (firstIn : first < size) (secondIn : second < size) :
      mass threshold (exchange weight first second) = mass threshold weight := by
    classical
    unfold mass
    apply Finset.sum_congr rfl; intro shape _
    rw [symmetry size shape weight first second firstIn secondIn]

  have localMass (symmetry : H1) (adjacent : H2) {size receiver donor : ℕ}
      (threshold : Nat.Partition size) (weight : ℕ → ℕ) (order : receiver < donor) (inRange : donor < size)
      (available : 0 < weight donor) (heavier : weight donor ≤ weight receiver) :
      weight donor * mass threshold weight ≤ (weight receiver + 1) * mass threshold (shiftBox weight receiver donor) := by
    have nextIn : receiver + 1 < size := by omega
    have receiverVal : exchange weight (receiver + 1) donor receiver = weight receiver := by
      simp [exchange, show receiver ≠ donor by omega]
    have donorVal : exchange weight (receiver + 1) donor (receiver + 1) = weight donor := by simp [exchange]
    have commutes : shiftBox (exchange weight (receiver + 1) donor) receiver (receiver + 1) =
        exchange (shiftBox weight receiver donor) (receiver + 1) donor := by
      funext index
      by_cases same : donor = receiver + 1
      · subst donor; simp [exchange, shiftBox]; split_ifs <;> simp_all
      · by_cases atReceiver : index = receiver <;> by_cases atNext : index = receiver + 1 <;>
          by_cases atDonor : index = donor <;>
          simp_all [exchange, shiftBox, ne_of_lt order, ne_of_gt order, Ne.symm same]
    have result := adjacent size threshold (exchange weight (receiver + 1) donor) receiver nextIn
      (by simpa [donorVal] using available) (by simpa [donorVal, receiverVal] using heavier)
    change exchange weight (receiver + 1) donor (receiver + 1) * mass threshold (exchange weight (receiver + 1) donor) ≤
      (exchange weight (receiver + 1) donor receiver + 1) * mass threshold
        (shiftBox (exchange weight (receiver + 1) donor) receiver (receiver + 1)) at result
    simpa only [donorVal, receiverVal, commutes, massExchange symmetry threshold _ nextIn inRange] using result

  have factorShift (weight : ℕ → ℕ) {size receiver donor : ℕ} (order : receiver < donor)
      (inRange : donor < size) (available : 0 < weight donor) :
      factorProduct (shiftBox weight receiver donor) size * weight donor = factorProduct weight size * (weight receiver + 1) := by
    have point (index : ℕ) : (shiftBox weight receiver donor index).factorial * (if index = donor then weight donor else 1) =
        (weight index).factorial * (if index = receiver then weight receiver + 1 else 1) := by
      by_cases first : index = receiver
      · subst index; simp [shiftBox, ne_of_lt order, Nat.factorial_succ, Nat.mul_comm]
      by_cases second : index = donor
      · subst index
        simp only [shiftBox, first, if_false, if_true, mul_one]
        simpa only [show weight donor - 1 + 1 = weight donor by omega, Nat.mul_comm] using
          (Nat.factorial_succ (weight donor - 1)).symm
      · simp [shiftBox, first, second]
    have result := Finset.prod_congr (s₁ := Finset.range size) rfl (fun index _ => point index)
    simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_range, inRange,
      show receiver < size by omega, if_true, factorProduct] using result

  have weightedShift (symmetry : H1) (adjacent : H2) {size receiver donor : ℕ}
      (threshold : Nat.Partition size) (weight : ℕ → ℕ) (order : receiver < donor) (inRange : donor < size)
      (available : 0 < weight donor) (heavier : weight donor ≤ weight receiver) :
      mass threshold weight * factorProduct weight size ≤
      mass threshold (shiftBox weight receiver donor) * factorProduct (shiftBox weight receiver donor) size := by
    have localBound := localMass symmetry adjacent threshold weight order inRange available heavier
    have factors := factorShift weight order inRange available
    apply Nat.le_of_mul_le_mul_left (c := weight donor) _ available
    calc
      weight donor * (mass threshold weight * factorProduct weight size) =
          (weight donor * mass threshold weight) * factorProduct weight size := by ring
      _ ≤ ((weight receiver + 1) * mass threshold (shiftBox weight receiver donor)) * factorProduct weight size :=
        Nat.mul_le_mul_right _ localBound
      _ = mass threshold (shiftBox weight receiver donor) * (factorProduct weight size * (weight receiver + 1)) := by ring
      _ = _ := by rw [← factors]; ring

  have shiftedSum (weight : ℕ → ℕ) {receiver donor : ℕ} (order : receiver < donor)
      (available : 0 < weight donor) (stop : ℕ) :
      initialSum (shiftBox weight receiver donor) stop + (if donor < stop then 1 else 0) =
      initialSum weight stop + (if receiver < stop then 1 else 0) := by
    have point (index : ℕ) : shiftBox weight receiver donor index + (if index = donor then 1 else 0) =
        weight index + (if index = receiver then 1 else 0) := by
      by_cases first : index = receiver
      · subst index; simp [shiftBox, ne_of_lt order]
      by_cases second : index = donor
      · subst index; simp [shiftBox, first]; omega
      · simp [shiftBox, first, second]
    have result := Finset.sum_congr (s₁ := Finset.range stop) rfl (fun index _ => point index)
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, initialSum] using result

  let shortage (target weight : ℕ → ℕ) (size : ℕ) : ℕ :=
    ∑ index ∈ Finset.range size, (target index - weight index)

  have decreaseShortage (target weight : ℕ → ℕ) {size receiver donor : ℕ}
      (order : receiver < donor) (inRange : donor < size) (deficient : weight receiver < target receiver)
      (surplus : target donor < weight donor) :
      shortage target (shiftBox weight receiver donor) size < shortage target weight size := by
    have point (index : ℕ) : (target index - shiftBox weight receiver donor index) +
        (if index = receiver then 1 else 0) = target index - weight index := by
      by_cases first : index = receiver
      · subst index; simp [shiftBox]; omega
      by_cases second : index = donor
      · subst index; simp [shiftBox, first]; omega
      · simp [shiftBox, first, second]
    have result := Finset.sum_congr (s₁ := Finset.range size) rfl (fun index _ => point index)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
      show receiver < size by omega, if_true] at result
    change shortage target (shiftBox weight receiver donor) size + 1 = shortage target weight size at result
    omega

  have transport {size : ℕ} (start target : ℕ → ℕ) (score : (ℕ → ℕ) → ℕ)
      (ordered : Antitone start) (outside : ∀ index, size ≤ index → start index = target index)
      (dominance : ∀ stop ≤ size, initialSum start stop ≤ initialSum target stop)
      (sameTotal : initialSum start size = initialSum target size)
      (single : ∀ (weight : ℕ → ℕ) (receiver donor : ℕ), receiver < donor → donor < size →
        0 < weight donor → weight donor ≤ weight receiver → score weight ≤ score (shiftBox weight receiver donor)) :
      score start ≤ score target := by
    classical
    have recurse : ∀ distance : ℕ, ∀ weight : ℕ → ℕ, shortage target weight size = distance →
        (∀ index, min (start index) (target index) ≤ weight index ∧ weight index ≤ max (start index) (target index)) →
        (∀ index, size ≤ index → weight index = target index) →
        (∀ stop ≤ size, initialSum weight stop ≤ initialSum target stop) →
        initialSum weight size = initialSum target size → score weight ≤ score target := by
      intro distance
      induction distance using Nat.strong_induction_on with
      | h distance previous =>
        intro weight measure box tail prefixBound total
        by_cases hasDonor : ∃ index : ℕ, index < size ∧ target index < weight index
        · let donor := Nat.find hasDonor
          obtain ⟨inRange, surplus⟩ : donor < size ∧ target donor < weight donor := Nat.find_spec hasDonor
          have before : ∀ index < donor, weight index ≤ target index := by
            intro index early
            have absent := Nat.find_min hasDonor early
            omega
          have existsReceiver : ∃ index < donor, weight index < target index := by
            by_contra none
            push_neg at none
            have equalBefore : initialSum weight donor = initialSum target donor := by
              apply Finset.sum_congr rfl; intro index belongs
              have early := Finset.mem_range.mp belongs
              exact le_antisymm (before index early) (none index early)
            have atNext := prefixBound (donor + 1) (by omega)
            rw [show initialSum weight (donor + 1) = initialSum weight donor + weight donor by simp only [initialSum, Finset.sum_range_succ],
              show initialSum target (donor + 1) = initialSum target donor + target donor by simp only [initialSum, Finset.sum_range_succ]] at atNext
            omega
          obtain ⟨receiver, order, deficient⟩ := existsReceiver
          have available : 0 < weight donor := by omega
          have heavy : weight donor ≤ weight receiver := by
            have initially := ordered (le_of_lt order)
            have donorBounds := box donor
            have into := box receiver
            omega
          let next := shiftBox weight receiver donor
          have nextBox : ∀ index, min (start index) (target index) ≤ next index ∧
              next index ≤ max (start index) (target index) := by
            intro index
            have bounds := box index
            by_cases first : index = receiver
            · subst index; simp only [next, shiftBox, if_pos rfl]; omega
            by_cases second : index = donor
            · have nextDonor : next donor = weight donor - 1 := by simp [next, shiftBox, ne_of_gt order]
              rw [second, nextDonor]
              have stillEnough : target donor ≤ weight donor - 1 := by omega
              exact ⟨(min_le_right _ (target donor)).trans stillEnough, (Nat.sub_le _ _).trans (box donor).2⟩
            · simpa [next, shiftBox, first, second] using bounds
          have nextTail : ∀ index, size ≤ index → next index = target index := by
            intro index past
            simpa [next, shiftBox, show index ≠ receiver by omega, show index ≠ donor by omega] using tail index past
          have nextPartial : ∀ stop ≤ size, initialSum next stop ≤ initialSum target stop := by
            intro stop small
            have relation := shiftedSum weight order available stop
            change initialSum (shiftBox weight receiver donor) stop ≤ initialSum target stop
            have old := prefixBound stop small
            by_cases enters : receiver < stop
            · by_cases exits : donor < stop
              · simp only [enters, exits, if_true] at relation; omega
              · have strict : initialSum weight stop < initialSum target stop :=
                  Finset.sum_lt_sum (fun index member => before index (by have := Finset.mem_range.mp member; omega))
                    ⟨receiver, Finset.mem_range.mpr enters, deficient⟩
                simp only [enters, exits, if_true, if_false] at relation; omega
            · simp only [enters, show ¬ donor < stop by omega, if_false] at relation; omega
          have nextTotal : initialSum next size = initialSum target size := by
            have relation := shiftedSum weight order available size
            simpa [next, inRange, show receiver < size by omega, total] using relation
          have smaller : shortage target next size < distance := by
            rw [← measure]; exact decreaseShortage target weight order inRange deficient surplus
          exact (single weight receiver donor order inRange available heavy).trans
            (previous _ smaller next rfl nextBox nextTail nextPartial nextTotal)
        · have below : ∀ index < size, weight index ≤ target index := by
            intro index inside; by_contra bad; exact hasDonor ⟨index, inside, by omega⟩
          have agreed : weight = target := by
            funext index
            by_cases inside : index < size
            · have lower := below index inside
              by_contra different
              have strict : initialSum weight size < initialSum target size :=
                Finset.sum_lt_sum (fun entry mem => below entry (Finset.mem_range.mp mem))
                  ⟨index, Finset.mem_range.mpr inside, by omega⟩
              omega
            · exact tail index (by omega)
          simp [agreed]
    exact recurse _ start rfl (fun index => ⟨min_le_left _ _, le_max_left _ _⟩) outside dominance sameTotal

  have normalized {size : ℕ} (threshold shape : Nat.Partition size) :
      g threshold shape = ((mass threshold (row shape) * factorProduct (row shape) size : ℕ) : ℚ) / size.factorial := by
    classical
    simp only [g, multinom, mass, factorProduct, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, div_div_eq_mul_div]

  intro symmetry adjacent size threshold higher lower dominates
  have comparison := transport (size := size) (row lower) (row higher)
    (fun weight => mass threshold weight * factorProduct weight size) (rowDecreases lower)
    (fun index past => (rowEnds lower past).trans (rowEnds higher past).symm)
    (fun stop _ => dominates stop) ((rowTotal lower).trans (rowTotal higher).symm)
    (fun weight _ _ order inRange available heavier => weightedShift symmetry adjacent threshold weight order inRange available heavier)
  rw [normalized, normalized]
  exact div_le_div_of_nonneg_right (by exact_mod_cast comparison) (by positivity)

end OMA.R_mo_506584_R1
