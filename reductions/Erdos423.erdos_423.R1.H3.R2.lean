import OMAReductions.R_Erdos423_erdos_423_R1

/-! The dyadic Hofstadter estimate is equivalent to zero density of even omissions and
of odd omissions `u` for which both `2*u-1` and `2*u+1` are omitted. Adjacent attained
values force their sum to be attained; a missing odd parent with only one missing child
therefore contributes at most half its previous normalized count at the next scale. -/

open Finset Filter Topology Erdos423

namespace OMA.R_Erdos423_erdos_423_R1_H3_R2

open Classical

def H1 : Prop :=
  ∀ seq : ℕ → ℕ, IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 2 ∈ Set.range (fun idx : ℕ => seq (idx + 1)) then 0 else 1) ≤ 2 ^ level

def H2 : Prop :=
  ∀ seq : ℕ → ℕ, IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    let attained := Set.range (fun idx : ℕ => seq (idx + 1))
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 1 ∉ attained ∧ 4 * pos + 1 ∉ attained ∧ 4 * pos + 3 ∉ attained
      then 1 else 0) ≤ 2 ^ level

theorem attainedBlock {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq)
    {first last value : ℕ} (hfirst : 1 ≤ first) (hlen : first < last)
    (hsum : value = ∑ idx ∈ Icc first last, seq idx) (hexceeds : seq last < value) :
    value ∈ Set.range (fun idx : ℕ => seq (idx + 1)) := by
  have existsIndex : ∃ idx : ℕ, value ≤ seq (idx + 1) :=
    ⟨value, (Nat.le_succ value).trans (hseq.le_apply (value + 1) (by omega))⟩
  let stop := Nat.find existsIndex
  have atStop : value ≤ seq (stop + 1) := Nat.find_spec existsIndex
  have beforeStop : last < stop + 1 :=
    (hseq.lt_iff_lt (by omega) (by omega)).mp (hexceeds.trans_le atStop)
  have prev := Nat.find_min existsIndex (show stop - 1 < Nat.find existsIndex by change stop - 1 < stop; omega)
  have prevBelow : seq stop < value := by simpa [show stop - 1 + 1 = stop by omega] using prev
  refine ⟨stop, ?_⟩
  by_contra hne
  change seq (stop + 1) ≠ value at hne
  apply (hseq.2.2 (stop + 1) (by omega)).2.2 value (by simpa using prevBelow) (by omega)
  exact ⟨first, last, hfirst, by omega, by omega, hsum⟩

theorem attainedAdjacent {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq) {value : ℕ}
    (hpos : 0 < value) (hleft : value ∈ Set.range (fun idx : ℕ => seq (idx + 1)))
    (hright : value + 1 ∈ Set.range (fun idx : ℕ => seq (idx + 1))) :
    2 * value + 1 ∈ Set.range (fun idx : ℕ => seq (idx + 1)) := by
  obtain ⟨left, hleft⟩ := hleft
  obtain ⟨right, hright⟩ := hright
  change seq (left + 1) = value at hleft
  change seq (right + 1) = value + 1 at hright
  have ordered : left < right := hseq.strictMono.lt_iff_lt.mp (show seq (left + 1) < seq (right + 1) by omega)
  have successive : right = left + 1 := by
    by_contra hne
    have below : seq (left + 1) < seq ((left + 1) + 1) := hseq.strictMono (Nat.lt_succ_self left)
    have above : seq ((left + 1) + 1) < seq (right + 1) := hseq.strictMono (by omega : left + 1 < right)
    omega
  apply attainedBlock hseq (first := left + 1) (last := right + 1) (by omega) (by omega) _ (by omega)
  have pair : Icc (left + 1) (right + 1) = {left + 1, right + 1} := by
    ext idx
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [pair, sum_pair (by omega : left + 1 ≠ right + 1)]
  omega

theorem pairSum (weight : ℕ → ℕ) (width : ℕ) :
    (∑ pos ∈ range (2 * width), weight pos) =
      ∑ pos ∈ range width, (weight (2 * pos) + weight (2 * pos + 1)) := by
  induction width with
  | zero => simp
  | succ width ih => simp only [Nat.mul_succ, sum_range_succ, ih]; omega

theorem shiftBound (weight : ℕ → ℕ) (hzero : weight 0 = 0) (width : ℕ) :
    (∑ pos ∈ range width, weight (2 * pos)) ≤ ∑ pos ∈ range width, weight (2 * pos + 2) := by
  have telescopes : (∑ pos ∈ range width, weight (2 * pos)) + weight (2 * width) =
      weight 0 + (∑ pos ∈ range width, weight (2 * pos + 2)) := by
    induction width with
    | zero => simp
    | succ width ih => simp only [Nat.mul_succ, sum_range_succ]; omega
  omega

theorem generationBound (hole fork : ℕ → ℕ) (hzero : hole 0 = 0)
    (hpair : ∀ pos, hole (4 * pos + 1) + hole (4 * pos + 3) ≤
      hole (2 * pos + 1) + fork pos + hole (2 * pos) + hole (2 * pos + 2)) (width : ℕ) :
    (∑ pos ∈ range (2 * width), hole (2 * pos + 1)) ≤
      (∑ pos ∈ range width, hole (2 * pos + 1)) + (∑ pos ∈ range width, fork pos) +
        2 * (∑ pos ∈ range width, hole (2 * pos + 2)) := by
  calc
    _ = ∑ pos ∈ range width, (hole (4 * pos + 1) + hole (4 * pos + 3)) := by
      rw [pairSum (fun pos => hole (2 * pos + 1))]
      apply sum_congr rfl
      intro pos _
      rw [show 2 * (2 * pos) + 1 = 4 * pos + 1 by omega,
        show 2 * (2 * pos + 1) + 1 = 4 * pos + 3 by omega]
    _ ≤ ∑ pos ∈ range width, (hole (2 * pos + 1) + fork pos + hole (2 * pos) + hole (2 * pos + 2)) :=
      sum_le_sum fun pos _ => hpair pos
    _ ≤ _ := by simp only [sum_add_distrib]; have := shiftBound hole hzero width; omega

theorem pairedHoles {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq) (pos : ℕ) :
    let attained := Set.range (fun idx : ℕ => seq (idx + 1))
    let hole := fun value : ℕ => if value = 0 ∨ value ∈ attained then 0 else 1
    let fork := if 2 * pos + 1 ∉ attained ∧ 4 * pos + 1 ∉ attained ∧ 4 * pos + 3 ∉ attained then 1 else 0
    hole (4 * pos + 1) + hole (4 * pos + 3) ≤ hole (2 * pos + 1) + fork + hole (2 * pos) + hole (2 * pos + 2) := by
  intro attained hole fork
  have bit : ∀ value, hole value ≤ 1 := by intro value; dsimp [hole]; split <;> decide
  have edge : ∀ value, hole (2 * value + 1) ≤ hole value + hole (value + 1) := by
    intro value
    by_cases hz : value = 0
    · subst value
      have hone : 1 ∈ attained := ⟨0, hseq.1⟩
      simp [hole, hone]
    by_cases hl : value ∈ attained
    · by_cases hr : value + 1 ∈ attained
      · have child : 2 * value + 1 ∈ attained := attainedAdjacent hseq (by omega) hl hr
        simp [hole, child]
      · have gone : hole (value + 1) = 1 := by simp [hole, hr]
        have := bit (2 * value + 1)
        omega
    · have gone : hole value = 1 := by simp [hole, hz, hl]
      have := bit (2 * value + 1)
      omega
  have leftEdge := edge (2 * pos)
  have rightEdge := edge (2 * pos + 1)
  rw [show 2 * (2 * pos) + 1 = 4 * pos + 1 by omega] at leftEdge
  rw [show 2 * (2 * pos + 1) + 1 = 4 * pos + 3 by omega,
    show 2 * pos + 1 + 1 = 2 * pos + 2 by omega] at rightEdge
  have leftBit := bit (4 * pos + 1)
  have rightBit := bit (4 * pos + 3)
  by_cases parent : 2 * pos + 1 ∈ attained
  · have zero : hole (2 * pos + 1) = 0 := by simp [hole, parent]
    omega
  have one : hole (2 * pos + 1) = 1 := by simp [hole, parent]
  by_cases left : 4 * pos + 1 ∈ attained
  · have zero : hole (4 * pos + 1) = 0 := by simp [hole, left]
    omega
  by_cases right : 4 * pos + 3 ∈ attained
  · have zero : hole (4 * pos + 3) = 0 := by simp [hole, right]
    omega
  have forked : fork = 1 := by simp [fork, parent, left, right]
  omega

theorem dyadicDecay (odds evens forks : ℕ → ℕ)
    (step : ∀ level, odds (level + 1) ≤ odds level + forks level + 2 * evens level)
    (evenDecay : ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start, scale * evens level ≤ 2 ^ level)
    (forkDecay : ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start, scale * forks level ≤ 2 ^ level) :
    ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start, scale * odds level ≤ 2 ^ level := by
  intro scale
  let factor := 2 * scale
  obtain ⟨evenStart, heven⟩ := evenDecay (3 * factor)
  obtain ⟨forkStart, hfork⟩ := forkDecay (3 * factor)
  let start := max evenStart forkStart
  have increment : ∀ level ≥ start, factor * (forks level + 2 * evens level) ≤ 2 ^ level := by
    intro level hlevel
    have hev := heven level ((le_max_left _ _).trans hlevel)
    have hfo := hfork level ((le_max_right _ _).trans hlevel)
    rw [Nat.mul_assoc] at hev hfo
    rw [Nat.mul_add, show factor * (2 * evens level) = 2 * (factor * evens level) by ring]
    omega
  have accumulated : ∀ level ≥ start, factor * odds level ≤ factor * odds start + 2 ^ level := by
    intro level hlevel
    induction level, hlevel using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ level hlevel ih =>
      have upper := Nat.mul_le_mul_left factor (step level)
      rw [Nat.add_assoc, Nat.mul_add] at upper
      have := increment level hlevel
      rw [pow_succ]
      omega
  refine ⟨max start (factor * odds start), ?_⟩
  intro level hlevel
  have hs : start ≤ level := (le_max_left _ _).trans hlevel
  have old : factor * odds start ≤ level := (le_max_right _ _).trans hlevel
  have growth : level < 2 ^ level := Nat.lt_pow_self (by decide)
  have total := accumulated level hs
  have twice : 2 * (scale * odds level) ≤ 2 * 2 ^ level := by
    rw [← Nat.mul_assoc]
    change factor * odds level ≤ 2 * 2 ^ level
    omega
  omega

theorem countBalance (attained : Set ℕ) (size : ℕ) :
    ((range size).filter (fun pos => pos + 1 ∈ attained)).card +
      (∑ pos ∈ range size, if pos + 1 ∈ attained then 0 else 1) = size := by
  have ones := sum_boole (R := ℕ) (fun pos : ℕ => pos + 1 ∉ attained) (range size)
  simp only [ite_not, Nat.cast_id] at ones
  rw [ones, card_filter_add_card_filter_not, card_range]

theorem rankBefore {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq) {size idx : ℕ}
    (before : size < seq (idx + 1)) :
    size ≤ idx + (∑ pos ∈ range size, if pos + 1 ∈ Set.range (fun loc : ℕ => seq (loc + 1)) then 0 else 1) := by
  let attained := Set.range (fun loc : ℕ => seq (loc + 1))
  have sub : (range size).filter (fun pos => pos + 1 ∈ attained) ⊆
      (range idx).image (fun loc => seq (loc + 1) - 1) := by
    intro pos hpos
    obtain ⟨hsmall, loc, heq⟩ := mem_filter.mp hpos
    have ltSize := mem_range.mp hsmall
    change seq (loc + 1) = pos + 1 at heq
    have ltIdx := hseq.strictMono.lt_iff_lt.mp (show seq (loc + 1) < seq (idx + 1) by omega)
    exact mem_image.mpr ⟨loc, mem_range.mpr ltIdx, by omega⟩
  have hcount : ((range size).filter (fun pos => pos + 1 ∈ attained)).card ≤ idx := by
    simpa using (card_le_card sub).trans card_image_le
  have balance := countBalance attained size
  change size ≤ idx + (∑ pos ∈ range size, if pos + 1 ∈ attained then 0 else 1)
  omega

theorem monotoneCount (weight : ℕ → ℕ) {small large : ℕ} (hle : small ≤ large) :
    (∑ pos ∈ range small, weight pos) ≤ ∑ pos ∈ range large, weight pos :=
  sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun _ _ _ => Nat.zero_le _)

theorem inversion {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq) (hole : ℕ → ℕ)
    (hholes : ∀ pos : ℕ, hole (pos + 1) = if pos + 1 ∈ Set.range (fun loc : ℕ => seq (loc + 1)) then 0 else 1)
    {idx size budget : ℕ} (hidx : 0 < idx) (count : (∑ pos ∈ range size, hole (pos + 1)) = budget)
    (fits : idx + budget ≤ size) : seq idx - idx ≤ budget := by
  by_contra! tooLarge
  have before : idx + budget < seq ((idx - 1) + 1) := by rw [show idx - 1 + 1 = idx by omega]; omega
  have rank := rankBefore hseq before
  simp_rw [← hholes] at rank
  have lower := monotoneCount (fun pos => hole (pos + 1)) fits
  omega

theorem main : H1 → H2 → OMA.R_Erdos423_erdos_423_R1.H3 := by
  intro evenHyp forkHyp seq hseq
  let attained := Set.range (fun idx : ℕ => seq (idx + 1))
  let hole := fun value : ℕ => if value = 0 ∨ value ∈ attained then 0 else 1
  let fork := fun pos : ℕ => if 2 * pos + 1 ∉ attained ∧ 4 * pos + 1 ∉ attained ∧ 4 * pos + 3 ∉ attained then 1 else 0
  let odds := fun level : ℕ => ∑ pos ∈ range (2 ^ level), hole (2 * pos + 1)
  let evens := fun level : ℕ => ∑ pos ∈ range (2 ^ level), hole (2 * pos + 2)
  let forks := fun level : ℕ => ∑ pos ∈ range (2 ^ level), fork pos
  have evenDecay : ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start, scale * evens level ≤ 2 ^ level := by
    intro scale
    obtain ⟨start, bound⟩ := evenHyp seq hseq scale
    exact ⟨start, fun level hlevel => by simpa [evens, hole, attained] using bound level hlevel⟩
  have forkDecay : ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start, scale * forks level ≤ 2 ^ level := forkHyp seq hseq
  have step : ∀ level, odds (level + 1) ≤ odds level + forks level + 2 * evens level := by
    intro level
    unfold odds
    rw [pow_succ']
    exact generationBound hole fork (by simp [hole]) (pairedHoles hseq) (2 ^ level)
  have oddDecay := dyadicDecay odds evens forks step evenDecay forkDecay
  have cover : ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start, scale * (odds level + evens level) ≤ 2 ^ level := by
    intro scale
    obtain ⟨oddStart, hodd⟩ := oddDecay (2 * scale)
    obtain ⟨evenStart, heven⟩ := evenDecay (2 * scale)
    refine ⟨max oddStart evenStart, fun level hlevel => ?_⟩
    have ho := hodd level ((le_max_left _ _).trans hlevel)
    have he := heven level ((le_max_right _ _).trans hlevel)
    rw [Nat.mul_assoc] at he ho
    rw [Nat.mul_add]
    omega
  have full : ∀ level, (∑ pos ∈ range (2 * 2 ^ level), hole (pos + 1)) = odds level + evens level := by
    intro level
    rw [pairSum (fun pos => hole (pos + 1)), sum_add_distrib]
  apply Metric.tendsto_atTop.mpr
  intro epsilon hpositive
  obtain ⟨factor, small⟩ := exists_nat_one_div_lt hpositive
  obtain ⟨start, bound⟩ := cover (factor + 1)
  refine ⟨start, fun level hlevel => ?_⟩
  have limit := bound level hlevel
  have atLeast := Nat.mul_le_mul_right (odds level + evens level) (show 1 ≤ factor + 1 by omega)
  simp only [Nat.one_mul] at atLeast
  have gap := inversion hseq hole (fun pos => by simp [hole, attained])
    (idx := 2 ^ level) (by positivity) (full level) (by omega)
  have scaled := (Nat.mul_le_mul_left (factor + 1) gap).trans limit
  have realBound : ((factor : ℝ) + 1) * ((seq (2 ^ level) - 2 ^ level : ℕ) : ℝ) ≤ (2 : ℝ) ^ level := by exact_mod_cast scaled
  have ratio : ((seq (2 ^ level) - 2 ^ level : ℕ) : ℝ) / (2 : ℝ) ^ level ≤ 1 / ((factor : ℝ) + 1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [mul_comm] using realBound
  simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ ((seq (2 ^ level) - 2 ^ level : ℕ) : ℝ) / (2 : ℝ) ^ level)] using ratio.trans_lt small

theorem missingBeforeTerm {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq) (idx : ℕ) :
    (∑ pos ∈ range (idx + 1), if pos + 1 ∈ Set.range (fun loc : ℕ => seq (loc + 1)) then 0 else 1) ≤
      seq (idx + 1) - (idx + 1) := by
  let attained := Set.range (fun loc : ℕ => seq (loc + 1))
  have positive : ∀ loc : ℕ, 0 < seq (loc + 1) := fun loc =>
    (Nat.zero_lt_succ loc).trans_le (hseq.le_apply (loc + 1) (by omega))
  have injective : Function.Injective (fun loc : ℕ => seq (loc + 1) - 1) := by
    intro first lastIndex same
    have hlo := positive first
    have hhi := positive lastIndex
    change seq (first + 1) - 1 = seq (lastIndex + 1) - 1 at same
    exact hseq.strictMono.injective (show seq (first + 1) = seq (lastIndex + 1) by omega)
  have sub : (range (idx + 1)).image (fun loc => seq (loc + 1) - 1) ⊆
      (range (seq (idx + 1))).filter (fun pos => pos + 1 ∈ attained) := by
    intro pos hpos
    obtain ⟨loc, hl, rfl⟩ := mem_image.mp hpos
    have hidx : loc ≤ idx := Nat.le_of_lt_succ (mem_range.mp hl)
    have order : seq (loc + 1) ≤ seq (idx + 1) := hseq.strictMono.monotone hidx
    have nonzero := positive loc
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), loc, by change seq (loc + 1) = seq (loc + 1) - 1 + 1; omega⟩
  have presentCount := card_le_card sub
  rw [card_image_of_injective _ injective, card_range] at presentCount
  have balance := countBalance attained (seq (idx + 1))
  have shorterCount := monotoneCount (fun pos : ℕ => if pos + 1 ∈ attained then 0 else 1)
    (hseq.le_apply (idx + 1) (by omega))
  change (∑ pos ∈ range (idx + 1), if pos + 1 ∈ attained then 0 else 1) ≤ seq (idx + 1) - (idx + 1)
  omega

theorem componentBounds {seq : ℕ → ℕ} (hseq : IsHofstadterSeq seq) (width : ℕ) (hwidth : 0 < width) :
    let attained := Set.range (fun idx : ℕ => seq (idx + 1))
    let absent := fun value : ℕ => if value ∈ attained then 0 else 1
    let fork := fun pos : ℕ => if 2 * pos + 1 ∉ attained ∧ 4 * pos + 1 ∉ attained ∧ 4 * pos + 3 ∉ attained then 1 else 0
    (∑ pos ∈ range width, absent (2 * pos + 2)) ≤ seq (2 * width) - 2 * width ∧
      (∑ pos ∈ range width, fork pos) ≤ seq (2 * width) - 2 * width := by
  intro attained absent fork
  have total := missingBeforeTerm hseq (2 * width - 1)
  rw [show 2 * width - 1 + 1 = 2 * width by omega] at total
  change (∑ pos ∈ range (2 * width), absent (pos + 1)) ≤ seq (2 * width) - 2 * width at total
  rw [pairSum (fun pos => absent (pos + 1)), sum_add_distrib] at total
  have sub : (∑ pos ∈ range width, fork pos) ≤ ∑ pos ∈ range width, absent (2 * pos + 1) := by
    apply sum_le_sum
    intro pos _
    dsimp only [fork]
    split
    · rename_i missing
      simp [absent, missing.1]
    · exact Nat.zero_le _
  change (∑ pos ∈ range width, absent (2 * pos + 1)) + (∑ pos ∈ range width, absent (2 * pos + 2)) ≤ _ at total
  omega

theorem scaledGap (converges : OMA.R_Erdos423_erdos_423_R1.H3) {seq : ℕ → ℕ}
    (hseq : IsHofstadterSeq seq) (scale : ℕ) : ∃ start : ℕ, ∀ level ≥ start,
    scale * (seq (2 * 2 ^ level) - 2 * 2 ^ level) ≤ 2 ^ level := by
  have positive : (0 : ℝ) < 1 / (2 * ((scale : ℝ) + 1)) := by positivity
  obtain ⟨start, bound⟩ := Metric.tendsto_atTop.mp (converges seq hseq) _ positive
  refine ⟨start, fun level hlevel => ?_⟩
  let gap := seq (2 * 2 ^ level) - 2 * 2 ^ level
  have nonneg : 0 ≤ ((seq (2 ^ (level + 1)) - 2 ^ (level + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (level + 1) := by positivity
  have ratio : (gap : ℝ) / (2 * (2 : ℝ) ^ level) < 1 / (2 * ((scale : ℝ) + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg nonneg, pow_succ', gap] using bound (level + 1) (by omega)
  have cross := (div_lt_div_iff₀ (by positivity) (by positivity)).mp ratio
  have realBound : (scale : ℝ) * gap ≤ (2 : ℝ) ^ level := by nlinarith [show 0 ≤ (gap : ℝ) by positivity]
  change scale * gap ≤ 2 ^ level
  exact_mod_cast realBound

theorem necessary : OMA.R_Erdos423_erdos_423_R1.H3 → H1 ∧ H2 := by
  intro converges
  constructor <;> intro seq hseq scale <;> obtain ⟨start, gap⟩ := scaledGap converges hseq scale <;>
    refine ⟨start, fun level hlevel => ?_⟩
  · exact (Nat.mul_le_mul_left scale (componentBounds hseq (2 ^ level) (by positivity)).1).trans (gap level hlevel)
  · exact (Nat.mul_le_mul_left scale (componentBounds hseq (2 ^ level) (by positivity)).2).trans (gap level hlevel)

theorem exactReduction : OMA.R_Erdos423_erdos_423_R1.H3 ↔ H1 ∧ H2 :=
  ⟨necessary, fun both => main both.1 both.2⟩

end OMA.R_Erdos423_erdos_423_R1_H3_R2
