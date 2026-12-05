import OMAStatements.S_oeis_a381003

namespace OMA.R_oeis_a381003_R1

open OMA.S_oeis_a381003 Filter

/-- A quadratic bound at indices outside the image of the forward recurrence. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, LexLeast b → ∀ n, 1 < n →
    (∀ j, 0 < j → j < n → j + b j ≠ n) → b n ≤ n ^ 2

/-- At arbitrarily large lengths, a least feasible prefix through n has small last entry.
A finite word enforces the recurrence whenever its right endpoint is present. -/
def H2 : Prop :=
  let feasible (w : List ℕ) : Prop := ∀ i < w.length,
    w.getD i 0 ≤ i ^ 2 ∧ (0 < i → 0 < w.getD i 0 ∧
      (i + w.getD i 0 < w.length →
        w.getD i 0 + w.getD (i - w.getD i 0) 0 = w.getD (i + w.getD i 0) 0))
  ∀ n : ℕ, 1 < n → ∀ L : ℕ, ∃ w : List ℕ,
    max L n < w.length ∧ feasible w ∧ w.getD n 0 < n ∧
      ∀ v : List ℕ, v.length = w.length → feasible v → ∀ i ≤ n,
        (∀ j < i, w.getD j 0 = v.getD j 0) → w.getD i 0 ≤ v.getD i 0

theorem shift_eq {b : ℕ → ℕ} (hz : b 0 = 0) (i t : ℕ) :
    shiftVal b i t = b (i - t) := by
  by_cases h : t ≤ i
  · simp [shiftVal, h]
  · simp [shiftVal, h, Nat.sub_eq_zero_of_le (by omega : i ≤ t), hz]

theorem half_valid : Valid (fun i => (i + 1) / 2) := by
  constructor
  · decide
  · intro i hi
    dsimp
    rw [shift_eq (by decide : (fun j : ℕ => (j + 1) / 2) 0 = 0)]
    constructor <;> omega

theorem quadratic_bound (h : H1) {b : ℕ → ℕ} (hb : LexLeast b) :
    ∀ n, b n ≤ n ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 1 < n
    · by_cases free : ∀ j, 0 < j → j < n → j + b j ≠ n
      · exact h b hb n hn free
      · push Not at free
        obtain ⟨j, hj, hjn, rfl⟩ := free
        have ht := (hb.1.2 j hj).1
        have he := (hb.1.2 j hj).2
        rw [shift_eq hb.1.1] at he
        have hsub := ih (j - b j) (lt_of_le_of_lt (Nat.sub_le ..) hjn)
        have hs : (j - b j) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (Nat.sub_le ..) 2
        have ht' : b j ≤ b j * b j := by
          simpa using Nat.mul_le_mul_right (b j) ht
        rw [← he]
        nlinarith only [hsub, hs, ht', Nat.zero_le (j * b j)]
    · interval_cases n
      · simp [hb.1.1]
      · have hle := hb.2 _ half_valid 1 (by
          intro i hi
          have : i = 0 := by omega
          simpa [this] using hb.1.1)
        simpa using hle

private theorem word_entry (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    (List.ofFn (fun j : Fin m => f j.val)).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- A bounded family of finite words has a limit that reappears to every finite depth. -/
private theorem word_limit (w : ℕ → List ℕ)
    (bound : ∀ k i, (w k).getD i 0 ≤ i ^ 2) :
    ∃ c : ℕ → ℕ, ∀ d, ∃ k ≥ d, ∀ i ≤ d, (w k).getD i 0 = c i := by
  let rows (k : ℕ) (i : ℕ) : Fin (i ^ 2 + 1) := ⟨(w k).getD i 0, by
    have := bound k i
    omega⟩
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq rows
  let c (i : ℕ) := (x i).val
  have agree (i : ℕ) : ∀ᶠ k in atTop, (w (φ k)).getD i 0 = c i := by
    have hi := tendsto_pi_nhds.mp hx i
    rw [nhds_discrete, tendsto_pure] at hi
    exact hi.mono (fun _ hk => congrArg Fin.val hk)
  have agreeThrough (d : ℕ) : ∀ᶠ k in atTop, ∀ i ≤ d, (w (φ k)).getD i 0 = c i := by
    induction d with
    | zero => simpa using agree 0
    | succ d ih =>
      filter_upwards [ih, agree (d + 1)] with k hk hlast i hi
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · simpa [he] using hlast
      · exact hk i (by omega)
  refine ⟨c, fun d => ?_⟩
  obtain ⟨k, hk, he⟩ := ((eventually_ge_atTop d).and (agreeThrough d)).exists
  exact ⟨φ k, hk.trans (hφ.id_le k), he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381003.main := by
  intro hbound hfinite b hb n hn
  classical
  have bb := quadratic_bound hbound hb
  choose w hlen hfeas hsmall hleast using hfinite n hn
  have long (k : ℕ) : k < (w k).length := lt_of_le_of_lt (le_max_left ..) (hlen k)
  have bounded (k i : ℕ) : (w k).getD i 0 ≤ i ^ 2 := by
    by_cases hi : i < (w k).length
    · exact (hfeas k i hi).1
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  obtain ⟨c, hc⟩ := word_limit w bounded
  have cz : c 0 = 0 := by
    obtain ⟨k, _, he⟩ := hc 0
    have hz := bounded k 0
    rw [he 0 le_rfl] at hz
    simpa using hz
  have cv : Valid c := by
    refine ⟨cz, fun i hi => ?_⟩
    obtain ⟨k, hk, he⟩ := hc (i + c i)
    have hend : i + c i < (w k).length := hk.trans_lt (long k)
    have hrec := (hfeas k i (by omega)).2 hi
    rw [he i (by omega)] at hrec
    obtain ⟨hp, hrec⟩ := hrec
    refine ⟨hp, ?_⟩
    rw [shift_eq cz]
    simpa only [he (i - c i) (by omega), he (i + c i) le_rfl] using hrec hend
  have compare (k i : ℕ) (hi : i ≤ n)
      (hprev : ∀ j < i, (w k).getD j 0 = b j) : (w k).getD i 0 ≤ b i := by
    let m := (w k).length
    let v := List.ofFn (fun j : Fin m => b j.val)
    have hv : v.length = m := List.length_ofFn
    have entry {j : ℕ} (hj : j < m) : v.getD j 0 = b j := word_entry b hj
    have hnm : n < m := lt_of_le_of_lt (le_max_right ..) (hlen k)
    rw [← entry (show i < m by omega)]
    apply hleast k v hv
    · intro j hj
      rw [hv] at hj
      rw [entry hj]
      refine ⟨bb j, fun hjpos => ⟨(hb.1.2 j hjpos).1, ?_⟩⟩
      intro hjend
      rw [hv] at hjend
      have hrec := (hb.1.2 j hjpos).2
      rw [shift_eq hb.1.1] at hrec
      simpa only [entry (lt_of_le_of_lt (Nat.sub_le ..) hj), entry hjend] using hrec
    · exact hi
    · intro j hj
      rw [entry (show j < m by omega)]
      exact hprev j hj
  have eqThrough (i : ℕ) : i ≤ n → c i = b i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have prior (j : ℕ) (hj : j < i) : c j = b j := ih j hj (by omega)
      have ble := hb.2 c cv i (fun j hj => (prior j hj).symm)
      obtain ⟨k, _, he⟩ := hc n
      have cle := compare k i hi (fun j hj => (he j (by omega)).trans (prior j hj))
      rw [he i hi] at cle
      exact le_antisymm cle ble
  obtain ⟨k, _, he⟩ := hc n
  rw [← eqThrough n le_rfl, ← he n le_rfl]
  exact hsmall k

end OMA.R_oeis_a381003_R1
