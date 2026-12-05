import OMAStatements.S_oeis_a365436

namespace OMA.S_oeis_a365436

private theorem a_step (n : ℕ) :
    a n = nextTerm n (fun i : Fin n => a i.val) := by
  unfold a
  rw [Nat.strongRecOn_eq]

private theorem a_power (r : ℕ) : a (2 ^ r) = 2 ^ r := by
  rw [a_step]
  simp [nextTerm, Nat.log2_two_pow]

private theorem a_one : a 1 = 1 := by simpa using a_power 0

private theorem a_two : a 2 = 2 := by simpa using a_power 1

private theorem a_other {n : ℕ} (hn : n ≠ 0) (hp : n ≠ 2 ^ n.log2) :
    a n = multiplier (fun i : Fin n => a i.val) (a (blockEnd n - n)) *
      a (blockEnd n - n) := by
  rw [a_step]
  simp [nextTerm, hn, hp]

private theorem a_between {r n : ℕ} (hl : 2 ^ r < n) (hu : n < 2 ^ (r + 1)) :
    a n = multiplier (fun i : Fin n => a i.val) (a (2 ^ (r + 1) - n)) *
      a (2 ^ (r + 1) - n) := by
  have hn : n ≠ 0 := by omega
  have hlog := (Nat.log2_eq_iff hn).2 ⟨hl.le, hu⟩
  have hp : n ≠ 2 ^ n.log2 := by rw [hlog]; omega
  simpa [blockEnd, hlog] using a_other hn hp

private theorem multiplier_admissible {n : ℕ} (prev : Fin n → ℕ) {factor : ℕ}
    (hf : 0 < factor) : admissible prev factor (multiplier prev factor) := by
  change sInf {m : ℕ | admissible prev factor m} ∈ {m : ℕ | admissible prev factor m}
  apply Nat.sInf_mem
  let bound := Finset.univ.sup prev + 1
  have hbound (i : Fin n) : prev i < bound :=
    Nat.lt_succ_of_le (Finset.le_sup (f := prev) (Finset.mem_univ i))
  refine ⟨bound, Nat.succ_pos _, ?_, ?_⟩
  · exact fun i _ => (hbound i).ne
  · exact fun i _ => ((hbound i).trans_le (Nat.le_mul_of_pos_right bound hf)).ne

private theorem multiplier_le {n : ℕ} {prev : Fin n → ℕ} {factor m : ℕ}
    (hm : admissible prev factor m) : multiplier prev factor ≤ m :=
  Nat.sInf_le (s := {k | admissible prev factor k}) hm

private theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hp : n = 2 ^ n.log2
      · have he : a n = 2 ^ n.log2 := (congrArg a hp).trans (a_power _)
        rw [he]
        positivity
      · have hbelow : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn.ne'
        have habove : n < blockEnd n := Nat.lt_log2_self
        have hlt : blockEnd n - n < n := by
          unfold blockEnd
          rw [pow_succ]
          omega
        have hf := ih (blockEnd n - n) hlt (by omega)
        rw [a_other hn.ne' hp]
        exact Nat.mul_pos (multiplier_admissible _ hf).1 hf

private theorem between_spec {r n : ℕ} (hl : 2 ^ r < n) (hu : n < 2 ^ (r + 1)) :
    ∃ m, admissible (fun i : Fin n => a i.val) (a (2 ^ (r + 1) - n)) m ∧
      a n = m * a (2 ^ (r + 1) - n) ∧
      ∀ q, admissible (fun i : Fin n => a i.val) (a (2 ^ (r + 1) - n)) q → m ≤ q :=
  ⟨_, multiplier_admissible _ (a_pos (by omega)), a_between hl hu, fun _ => multiplier_le⟩

private def FreshThrough (bound : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, 0 < i → i < j → j ≤ bound → a i ≠ a j

private def PrimeBound (bound : ℕ) : Prop :=
  ∀ ⦃i p : ℕ⦄, 0 < i → i ≤ bound → p.Prime → p ∣ a i → p ≤ bound

private def PowersAtOwnIndex (bound : ℕ) : Prop :=
  ∀ ⦃i e : ℕ⦄, 0 < i → i ≤ bound → a i = 2 ^ e → i = 2 ^ e

private theorem prefix_inj {bound i j : ℕ} (h : FreshThrough bound)
    (hi : 0 < i) (hiB : i ≤ bound) (hj : 0 < j) (hjB : j ≤ bound)
    (he : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h hi hij hjB he).elim
  · exact hij
  · exact (h hj hij hiB he.symm).elim

-- A prime above the factors in the closed prefix is an admissible multiplier
-- throughout the next open block. Within the block it can divide earlier
-- terms only where it was itself the multiplier.
private theorem block_multiplier {r q : ℕ}
    (hq : q.Prime) (hLq : 2 ^ r < q)
    (hfresh : FreshThrough (2 ^ r)) (hbound : PrimeBound (2 ^ r)) :
    ∀ n, 2 ^ r < n → n < 2 ^ (r + 1) →
      ∃ m, admissible (fun i : Fin n => a i.val) (a (2 ^ (r + 1) - n)) m ∧
        a n = m * a (2 ^ (r + 1) - n) ∧ m ≤ q := by
  let L := (2 : ℕ) ^ r
  let U := (2 : ℕ) ^ (r + 1)
  have hUL : U = L * 2 := pow_succ _ _
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hreflect {i : ℕ} (hiL : L < i) (hiU : i < U) :
      0 < U - i ∧ U - i ≤ L := by omega
  have hnodi {i : ℕ} (hi : 0 < i) (hiL : i ≤ L) : ¬ q ∣ a i :=
    fun hd => (not_le_of_gt hLq) (hbound hi hiL hq hd)
  change ∀ n, L < n → n < U →
    ∃ m, admissible (fun i : Fin n => a i.val) (a (U - n)) m ∧
      a n = m * a (U - n) ∧ m ≤ q
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hnL hnU
      have hprior {i : ℕ} (hi : 0 < i) (hin : i < n) (hd : q ∣ a i) :
          L < i ∧ a i = q * a (U - i) := by
        have hiL : L < i := lt_of_not_ge fun h => hnodi hi h hd
        have hiU := hin.trans hnU
        obtain ⟨m, hm, he, hmq⟩ := ih i hin hiL hiU
        have hdiv : q ∣ m := by
          rw [he] at hd
          exact (hq.dvd_mul.mp hd).resolve_right
            (hnodi (hreflect hiL hiU).1 (hreflect hiL hiU).2)
        have hm_eq := le_antisymm hmq (Nat.le_of_dvd hm.1 hdiv)
        exact ⟨hiL, he.trans (congrArg (fun k => k * a (U - i)) hm_eq)⟩
      have hq_ok : admissible (fun i : Fin n => a i.val) (a (U - n)) q := by
        refine ⟨hq.pos, ?_, ?_⟩
        · intro i hi he
          change a i.val = q at he
          have hd : q ∣ a i.val := by rw [he]
          obtain ⟨hiL, hiEq⟩ := hprior hi i.isLt hd
          have hiU := i.isLt.trans hnU
          have hfactor : a (U - i.val) = 1 := by
            apply Nat.mul_left_cancel hq.pos
            simpa only [Nat.mul_one] using hiEq.symm.trans he
          have hindex := prefix_inj hfresh
            (hreflect hiL hiU).1 (hreflect hiL hiU).2
            (show 0 < 1 by decide) (show 1 ≤ L by omega) (hfactor.trans a_one.symm)
          have hin := i.isLt
          omega
        · intro i hi he
          change a i.val = q * a (U - n) at he
          have hd : q ∣ a i.val := by rw [he]; exact dvd_mul_right q _
          obtain ⟨hiL, hiEq⟩ := hprior hi i.isLt hd
          have hiU := i.isLt.trans hnU
          have hfactor := Nat.mul_left_cancel hq.pos (hiEq.symm.trans he)
          have hindex := prefix_inj hfresh
            (hreflect hiL hiU).1 (hreflect hiL hiU).2
            (hreflect hnL hnU).1 (hreflect hnL hnU).2 hfactor
          have hin := i.isLt
          omega
      obtain ⟨m, hm, he, hmin⟩ := between_spec hnL hnU
      exact ⟨m, hm, he, hmin q hq_ok⟩

-- A power-of-two product would have a power-of-two multiplier. The bound
-- makes that multiplier a fixed value already present before this block.
private theorem block_not_power {r n m e : ℕ} (hn : 2 ^ r < n)
    (hm : admissible (fun i : Fin n => a i.val) (a (2 ^ (r + 1) - n)) m)
    (ha : a n = m * a (2 ^ (r + 1) - n)) (hmu : m < 2 ^ (r + 1)) :
    a n ≠ 2 ^ e := by
  intro he
  have hd : m ∣ 2 ^ e := by rw [← he, ha]; exact dvd_mul_right m _
  obtain ⟨s, -, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hs : s ≤ r := by
    by_contra! h
    have hpow : (2 : ℕ) ^ (r + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) h
    omega
  have hsmall : (2 : ℕ) ^ s ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hs
  exact hm.2.1 ⟨2 ^ s, hsmall.trans_lt hn⟩ (by positivity) ((a_power s).trans hm_eq.symm)

private theorem close_block {r : ℕ} (hr : 1 ≤ r)
    (hfresh : FreshThrough (2 ^ r)) (hbound : PrimeBound (2 ^ r))
    (hpowers : PowersAtOwnIndex (2 ^ r)) :
    FreshThrough (2 ^ (r + 1)) ∧ PrimeBound (2 ^ (r + 1)) ∧
      PowersAtOwnIndex (2 ^ (r + 1)) := by
  let L := (2 : ℕ) ^ r
  let U := (2 : ℕ) ^ (r + 1)
  have hUL : U = L * 2 := pow_succ _ _
  have hL2 : 2 ≤ L := by simpa [L] using Nat.pow_le_pow_right (n := 2) (by decide) hr
  obtain ⟨q, hq, hLq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  have hqU : q < U := by
    by_contra! h
    have he : q = U := by omega
    have hd : q ∣ (2 : ℕ) ^ (r + 1) := he ▸ dvd_rfl
    have := Nat.le_of_dvd (show 0 < (2 : ℕ) by decide) (hq.dvd_of_dvd_pow hd)
    omega
  have hblock := block_multiplier hq hLq hfresh hbound
  have hpowersU : PowersAtOwnIndex U := by
    intro i e hi hiU he
    by_cases hiL : i ≤ L
    · exact hpowers hi hiL he
    · by_cases hiU' : i < U
      · obtain ⟨m, hm, ha, hmq⟩ := hblock i (by omega) hiU'
        exact (block_not_power (by omega : L < i) hm ha (hmq.trans_lt hqU) he).elim
      · have hi_eq : i = U := by omega
        simpa [hi_eq, U, a_power] using he
  refine ⟨?_, ?_, hpowersU⟩
  · intro i j hi hij hjU he
    by_cases hjL : j ≤ L
    · exact hfresh hi hij hjL he
    · by_cases hjU' : j < U
      · obtain ⟨m, hm, ha, _⟩ := hblock j (by omega) hjU'
        exact hm.2.2 ⟨i, hij⟩ hi (he.trans ha)
      · have hj_eq : j = U := by omega
        have hj_val : a j = U := by rw [hj_eq]; exact a_power (r + 1)
        have hi_eq : i = U := hpowersU hi (by omega) (he.trans hj_val)
        omega
  · intro i p hi hiU hp hd
    by_cases hiL : i ≤ L
    · exact (hbound hi hiL hp hd).trans (by omega)
    · by_cases hiU' : i < U
      · obtain ⟨m, hm, ha, hmq⟩ := hblock i (by omega) hiU'
        rw [ha] at hd
        rcases hp.dvd_mul.mp hd with hpm | hpf
        · exact (Nat.le_of_dvd hm.1 hpm).trans (hmq.trans hqU.le)
        · have hpk : p ≤ L := hbound (by omega : 0 < U - i)
            (by omega : U - i ≤ L) hp hpf
          omega
      · have hi_eq : i = U := by omega
        have hi_val : a i = U := by rw [hi_eq]; exact a_power (r + 1)
        rw [hi_val] at hd
        have := Nat.le_of_dvd (show 0 < (2 : ℕ) by decide) (hp.dvd_of_dvd_pow hd)
        omega

private theorem closed_prefix (r : ℕ) :
    FreshThrough (2 ^ (r + 1)) ∧ PrimeBound (2 ^ (r + 1)) ∧
      PowersAtOwnIndex (2 ^ (r + 1)) := by
  induction r with
  | zero =>
      change FreshThrough 2 ∧ PrimeBound 2 ∧ PowersAtOwnIndex 2
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi hij hj
        have hi' : i = 1 := by omega
        have hj' : j = 2 := by omega
        simp [hi', hj', a_one, a_two]
      · intro i p hi hi₂ _ hd
        have hle := Nat.le_of_dvd (a_pos hi) hd
        have hi' : i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl <;> simp only [a_one, a_two] at hle <;> omega
      · intro i e hi hi₂ he
        have hi' : i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl <;> simpa only [a_one, a_two] using he
  | succ r ih =>
      exact close_block (Nat.succ_pos r) ih.1 ih.2.1 ih.2.2

-- At an open-block endpoint the reflected factor is a(1) = 1. Once the
-- lesser positive values have occurred, the target is either already in
-- the prefix or is the minimum chosen at that endpoint.
private theorem covers_through (t : ℕ) :
    ∃ B, ∀ y, 0 < y → y ≤ t → ∃ i, 0 < i ∧ i ≤ B ∧ a i = y := by
  induction t with
  | zero => exact ⟨0, fun _ hy ht => (not_le_of_gt hy ht).elim⟩
  | succ t ih =>
      obtain ⟨B, hB⟩ := ih
      let r := B + 1
      let L := (2 : ℕ) ^ r
      let U := (2 : ℕ) ^ (r + 1)
      let n := U - 1
      have hUL : U = L * 2 := pow_succ _ _
      have hL2 : 2 ≤ L := by
        simpa [L] using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ r by omega)
      have hBL : B < L := (Nat.lt_succ_self B).trans (Nat.lt_two_pow_self (n := r))
      have hnL : L < n := by omega
      have hnU : n < U := by omega
      have hnB := hBL.trans hnL
      have htarget : ∃ i, 0 < i ∧ i ≤ n ∧ a i = t + 1 := by
        by_cases hfound : ∃ i, 0 < i ∧ i < n ∧ a i = t + 1
        · obtain ⟨i, hi, hin, he⟩ := hfound
          exact ⟨i, hi, hin.le, he⟩
        · have href : U - n = 1 := by omega
          obtain ⟨m, hm, ha, hmin⟩ := between_spec hnL hnU
          change a n = m * a (U - n) at ha
          have hf : a (U - n) = 1 := by rw [href, a_one]
          have hu : unused (fun i : Fin n => a i.val) (t + 1) :=
            fun i hi he => hfound ⟨i.val, hi, i.isLt, he⟩
          have ht : admissible (fun i : Fin n => a i.val) (a (U - n)) (t + 1) := by
            refine ⟨by omega, hu, ?_⟩
            simpa only [hf, Nat.mul_one] using hu
          have hm_eq : m = t + 1 := by
            apply le_antisymm (hmin _ ht)
            by_contra! hlt
            obtain ⟨i, hi, hiB, he⟩ := hB m hm.1 (by omega)
            exact hm.2.1 ⟨i, hiB.trans_lt hnB⟩ hi he
          exact ⟨n, by omega, le_rfl, by simpa only [hf, Nat.mul_one, hm_eq] using ha⟩
      refine ⟨n, ?_⟩
      intro y hy hyt
      by_cases h : y ≤ t
      · obtain ⟨i, hi, hiB, he⟩ := hB y hy h
        exact ⟨i, hi, hiB.trans hnB.le, he⟩
      · have hy_eq : y = t + 1 := by omega
        simpa only [hy_eq] using htarget

end OMA.S_oeis_a365436

open OMA.S_oeis_a365436 in
theorem OMA.solution : type_of% @OMA.S_oeis_a365436.main := by
  refine ⟨fun _ hi => a_pos hi, ?_, ?_⟩
  · intro i hi j hj he
    change 0 < i at hi
    change 0 < j at hj
    have hmax : max i j ≤ (2 : ℕ) ^ (max i j + 1) :=
      (Nat.lt_succ_self _).le.trans (Nat.lt_two_pow_self (n := max i j + 1)).le
    have hiB := (le_max_left i j).trans hmax
    have hjB := (le_max_right i j).trans hmax
    exact prefix_inj (closed_prefix (max i j)).1 hi hiB hj hjB he
  · intro y hy
    obtain ⟨B, hB⟩ := covers_through y
    obtain ⟨i, hi, _, he⟩ := hB y hy le_rfl
    exact ⟨i, hi, he⟩
