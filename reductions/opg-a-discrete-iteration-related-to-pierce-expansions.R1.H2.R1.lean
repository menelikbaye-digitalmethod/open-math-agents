import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1

/-!
# Pierce trajectories within dyadic quotient bands

The quotient bands are contiguous because positive remainders decrease. There are
at most one plus the binary logarithm of the dividend many bands. The reduction
groups together all bands for which the squared quotients follow a quadratic.
The coefficients may vary among bands. Affine quotients are included.

The first branch also handles an entire orbit admitting polynomial pieces.
Each piece may be a polynomial in either its quotient values or its remainder
values. Its cost is its squared degree times one plus the binary logarithm
of its starting remainder for quotient models, or of its largest quotient
(with a minimum of two) for remainder models. A total cost at most the square
of one plus the binary logarithm of the dividend suffices. The remaining
question concerns only bands with no square-quadratic model, lying on orbits
without such a partition.
-/

namespace OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

def H1 : Prop := (∃ C : ℕ, ∀ a b length k : ℕ, 0 < b → b < a → length ≤ pierceLength a b →
    let q (i : ℕ) := a / (((a % ·)^[i]) b)
    (∀ i < length, Nat.log 2 (q i) = k) →
    (∃ A B D : ℝ, ∀ i < length, (q i : ℝ)^2 = A*(i:ℝ)^2+B*i+D) →
    length ≤ C * Nat.log 2 a) ∧
  ∀ a b : ℕ, 0 < b → b < a → (∃ (pieces : ℕ) (cut : ℕ → ℕ) (P : ℕ → Polynomial ℝ) (useRemainder : ℕ → Bool),
    cut 0 = 0 ∧ cut pieces = pierceLength a b ∧ Monotone cut ∧
    (∀ j < pieces, 0 < (P j).natDegree ∧ ∀ i < cut (j+1)-cut j,
      ((if useRemainder j then (((a % ·)^[cut j+i]) b)
        else a / (((a % ·)^[cut j+i]) b) : ℕ) : ℝ) = (P j).eval (i:ℝ)) ∧
    (∑ j ∈ Finset.range pieces, (P j).natDegree^2 *
      (Nat.log 2 (if useRemainder j then max 2 (a / (((a % ·)^[cut j+(cut (j+1)-cut j-1)]) b))
        else (((a % ·)^[cut j]) b))+1)) ≤ (Nat.log 2 a+1)^2) →
    pierceLength a b ≤ 2059*(Nat.log 2 a+1)^2

def H2 : Prop :=
  ∃ C : ℕ, ∀ a b u length k : ℕ, 0 < b → b < a → ¬(∃ (pieces : ℕ) (cut : ℕ → ℕ) (P : ℕ → Polynomial ℝ) (useRemainder : ℕ → Bool),
    cut 0 = 0 ∧ cut pieces = pierceLength a b ∧ Monotone cut ∧
    (∀ j < pieces, 0 < (P j).natDegree ∧ ∀ i < cut (j+1)-cut j,
      ((if useRemainder j then (((a % ·)^[cut j+i]) b)
        else a / (((a % ·)^[cut j+i]) b) : ℕ) : ℝ) = (P j).eval (i:ℝ)) ∧
    (∑ j ∈ Finset.range pieces, (P j).natDegree^2 *
      (Nat.log 2 (if useRemainder j then max 2 (a / (((a % ·)^[cut j+(cut (j+1)-cut j-1)]) b))
        else (((a % ·)^[cut j]) b))+1)) ≤ (Nat.log 2 a+1)^2) →
    u+length ≤ pierceLength a b →
    let q (i : ℕ) := a / (((a % ·)^[u+i]) b)
    (∀ i < length, Nat.log 2 (q i) = k) →
    (¬ ∃ A B D : ℝ, ∀ i < length, (q i : ℝ)^2 = A*(i:ℝ)^2+B*i+D) →
    length ≤ C * Nat.log 2 a

theorem remainder_succ (a b i : ℕ) :
    ((a % ·)^[(i + 1)]) b = a % (((a % ·)^[i]) b) := by
  simp only [Function.iterate_succ_apply']

theorem remainder_add (a b i j : ℕ) :
    ((a % ·)^[j]) (((a % ·)^[i]) b) = ((a % ·)^[(i + j)]) b := by
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem remaining_length (a b i : ℕ) (hi : i ≤ pierceLength a b) :
    pierceLength a ((((a % ·)^[i]) b)) = pierceLength a b - i := by
  induction i with
  | zero => simp
  | succ j ih =>
      have ihj := ih (by omega)
      have hp : (((a % ·)^[j]) b) ≠ 0 := by
        intro hz
        rw [hz, pierceLength] at ihj
        omega
      have hl : pierceLength a (a % (((a % ·)^[j]) b)) + 1 =
          pierceLength a ((((a % ·)^[j]) b)) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp
        rw [hm, pierceLength]
      rw [remainder_succ]
      omega

theorem remainder_pos (a b i : ℕ) (hi : i < pierceLength a b) :
    0 < (((a % ·)^[i]) b) := by
  have hl := remaining_length a b i (by omega)
  by_contra! hn
  have hzero : (((a % ·)^[i]) b) = 0 := by omega
  rw [hzero, pierceLength] at hl
  omega

theorem main : H1 → H2 → OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1.H2 := by
  intro h1 h2

  let remainder (a b i : ℕ) : ℕ := ((a % ·)^[i]) b

  let quotient (a b i : ℕ) : ℕ := a / remainder a b i

  let band (a b i : ℕ) : ℕ := Nat.log 2 (quotient a b i)

  have remainder_antitone (a b i j : ℕ) (hij : i ≤ j) (hj : j < pierceLength a b) :
      remainder a b j ≤ remainder a b i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hlow ih =>
        have hp := remainder_pos a b j (by omega)
        have step : remainder a b (j + 1) = a % remainder a b j := remainder_succ a b j
        rw [step]
        exact (Nat.mod_lt _ hp).le.trans (ih (by omega))

  have band_monotone (a b i j : ℕ) (hij : i ≤ j) (hj : j < pierceLength a b) :
      band a b i ≤ band a b j := by
    apply Nat.log_mono_right
    unfold quotient
    exact Nat.div_le_div_left (remainder_antitone a b i j hij hj) (remainder_pos a b j hj)

  have band_le (a b i : ℕ) :
      band a b i ≤ Nat.log 2 a := by
    unfold band quotient
    exact Nat.log_mono_right (Nat.div_le_self _ _)


  let IsBand (a b length k : ℕ) : Prop :=
    ∀ i < length, band a b i = k


  let quadraticSquares (a b length : ℕ) : Prop :=
    ∃ A B D : ℝ, ∀ i < length, (quotient a b i : ℝ)^2 = A*(i:ℝ)^2+B*i+D

  have band_add (a b i j : ℕ) :
      band a (remainder a b i) j = band a b (i + j) := by
    have step : remainder a (remainder a b i) j = remainder a b (i + j) := remainder_add a b i j
    simp only [band, quotient, step]

  have band_fibre_bound (a b k bound : ℕ) (hba : b < a)
      (h : ∀ u start length t : ℕ, start = remainder a b u → u+length ≤ pierceLength a b → 0 < start → start < a → length ≤ pierceLength a start →
        IsBand a start length t → length ≤ bound) :
      ((Finset.range (pierceLength a b)).filter (fun i => band a b i = k)).card ≤ bound := by
    let S := (Finset.range (pierceLength a b)).filter (fun i => band a b i = k)
    change S.card ≤ bound
    by_cases hn : S.Nonempty
    · let lo := S.min' hn
      let hi := S.max' hn
      have lo_mem : lo ∈ S := Finset.min'_mem S hn
      have hi_mem : hi ∈ S := Finset.max'_mem S hn
      have lo_lt : lo < pierceLength a b := Finset.mem_range.mp (Finset.mem_filter.mp lo_mem).1
      have hi_lt : hi < pierceLength a b := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
      have hlo : band a b lo = k := (Finset.mem_filter.mp lo_mem).2
      have hhi : band a b hi = k := (Finset.mem_filter.mp hi_mem).2
      have interval : S = Finset.Icc lo hi := by
        ext i
        simp only [Finset.mem_Icc]
        constructor
        · intro hs
          exact ⟨Finset.min'_le S i hs, Finset.le_max' S i hs⟩
        · rintro ⟨left, right⟩
          have hlt : i < pierceLength a b := by omega
          have low := band_monotone a b lo i left hlt
          have up := band_monotone a b i hi right hi_lt
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
      rw [interval, Nat.card_Icc]
      have hstart := remainder_pos a b lo lo_lt
      have hstart' : remainder a b lo < a := by
        have hleb := remainder_antitone a b 0 lo (Nat.zero_le _) lo_lt
        exact hleb.trans_lt hba
      have length_le : hi + 1 - lo ≤ pierceLength a (remainder a b lo) := by
        rw [remaining_length a b lo (by omega)]
        omega
      have lohi : lo ≤ hi := Finset.min'_le S hi hi_mem
      refine h lo _ _ k rfl (by omega) hstart hstart' length_le ?_
      intro i hi'
      rw [band_add]
      have in_interval : lo + i ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← interval] at in_interval
      exact (Finset.mem_filter.mp in_interval).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact Nat.zero_le _

  change ∃ C : ℕ, ∀ a b : ℕ, 0 < b → b < a → pierceLength a b ≤ C * Nat.log 2 a ^ 2
  obtain ⟨⟨C1, h1⟩, hBudget⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  refine ⟨8236 + 2 * (C1 + C2), ?_⟩
  intro a b hb hba
  have logPos : 0 < Nat.log 2 a := Nat.log_pos (by decide) (by omega)
  by_cases budget : (∃ (pieces : ℕ) (cut : ℕ → ℕ) (P : ℕ → Polynomial ℝ) (useRemainder : ℕ → Bool),
    cut 0 = 0 ∧ cut pieces = pierceLength a b ∧ Monotone cut ∧
    (∀ j < pieces, 0 < (P j).natDegree ∧ ∀ i < cut (j+1)-cut j,
      ((if useRemainder j then (((a % ·)^[cut j+i]) b)
        else a / (((a % ·)^[cut j+i]) b) : ℕ) : ℝ) = (P j).eval (i:ℝ)) ∧
    (∑ j ∈ Finset.range pieces, (P j).natDegree^2 *
      (Nat.log 2 (if useRemainder j then max 2 (a / (((a % ·)^[cut j+(cut (j+1)-cut j-1)]) b))
        else (((a % ·)^[cut j]) b))+1)) ≤ (Nat.log 2 a+1)^2)
  · have easy := hBudget a b hb hba budget
    have ratio : Nat.log 2 a+1 ≤ 2*Nat.log 2 a := by omega
    have square := Nat.pow_le_pow_left ratio 2
    calc pierceLength a b ≤ 2059*(Nat.log 2 a+1)^2 := easy
         _ ≤ 2059*(2*Nat.log 2 a)^2 := Nat.mul_le_mul_left _ square
         _ ≤ _ := by ring_nf; omega
  have cover : (Finset.range (pierceLength a b) : Set ℕ).MapsTo
       (band a b) (Finset.range (Nat.log 2 a + 1) : Set ℕ) := by
    intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (band_le a b i))
  calc
    pierceLength a b =
        ∑ k ∈ Finset.range (Nat.log 2 a + 1),
          ((Finset.range (pierceLength a b)).filter (fun i => band a b i = k)).card := by
      simpa only [Finset.card_range] using Finset.card_eq_sum_card_fiberwise cover
    _ ≤ ∑ _ ∈ Finset.range (Nat.log 2 a + 1), (C1 + C2) * Nat.log 2 a := by
      apply Finset.sum_le_sum
      intro k _
      apply band_fibre_bound a b k _ hba
      intro u start length t startEq within hs hs' hl ht
      by_cases squares : quadraticSquares a start length
      · exact (h1 a start length t hs hs' hl ht squares).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      · have shift (i : ℕ) : quotient a start i = quotient a b (u+i) := by
          rw [startEq]
          unfold quotient
          change a / (((a % ·)^[i]) (((a % ·)^[u]) b)) = a / (((a % ·)^[u+i]) b)
          rw [remainder_add]
        have hard := h2 a b u length t hb hba budget within
          (fun i hi => by change Nat.log 2 (quotient a b (u+i)) = t; rw [←shift]; exact ht i hi)
          (by
            rintro ⟨A,B,D,hit⟩
            apply squares
            refine ⟨A,B,D,fun i hi => ?_⟩
            rw [shift]
            exact hit i hi)
        exact hard.trans
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    _ = (Nat.log 2 a + 1) * ((C1 + C2) * Nat.log 2 a) := by simp
    _ ≤ (2 * Nat.log 2 a) * ((C1 + C2) * Nat.log 2 a) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (2*(C1+C2))*Nat.log 2 a^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1
