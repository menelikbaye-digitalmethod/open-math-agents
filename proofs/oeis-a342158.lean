import OMAStatements.S_oeis_a342158
import Mathlib

-- Problem: oeis-a342158 (statement written in this run, statements/oeis-a342158.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a342158

namespace DecimalRemainder

lemma prefix_large {q r x : ℕ} (h : Prefix q r x) : 10 ≤ x := by
  rcases h with ⟨hq, _, _, e, m, _, rfl⟩
  have hp : 1 ≤ 10 ^ e := Nat.one_le_pow _ _ (by omega)
  calc
    10 ≤ 10 * q + r := by omega
    _ = (10 * q + r) * 1 := by simp
    _ ≤ (10 * q + r) * 10 ^ e := Nat.mul_le_mul_left _ hp
    _ ≤ _ := Nat.le_add_right _ _

lemma prefix_leading {q r x : ℕ} (h : Prefix q r x) : Leading q x := by
  rcases h with ⟨hq, hq', hr, e, m, hm, rfl⟩
  refine ⟨hq, hq', e + 1, ?_, ?_⟩
  · rw [pow_succ]
    calc
      q * (10 ^ e * 10) = (10 * q) * 10 ^ e := by ac_rfl
      _ ≤ (10 * q + r) * 10 ^ e := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  · rw [pow_succ]
    calc
      _ < (10 * q + r) * 10 ^ e + 10 ^ e := Nat.add_lt_add_left hm _
      _ = (10 * q + r + 1) * 10 ^ e := by simp only [Nat.add_mul, Nat.one_mul]
      _ ≤ (10 * (q + 1)) * 10 ^ e := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) * (10 ^ e * 10) := by ac_rfl

-- A one-digit term can impose a leading digit on the next term. Zero means no restriction.
structure State where
  seen : Finset ℕ
  last : ℕ
  required : ℕ
  required_lt : required < 10

def Candidate (s : State) (x : ℕ) : Prop :=
  x ∉ s.seen ∧ (s.required ≠ 0 → Leading s.required x) ∧ Admissible s.last x

lemma hasCandidate (s : State) : ∃ x, Candidate s x := by
  let d := if s.required = 0 then 1 else s.required
  have hd : 0 < d ∧ d < 10 := by
    dsimp [d]
    split <;> have := s.required_lt <;> omega
  let e := s.seen.sup id
  let x := (10 * d + s.last % d) * 10 ^ e
  have hp : Prefix d (s.last % d) x := by
    have hr := Nat.mod_lt s.last hd.1
    refine ⟨hd.1, hd.2, by omega, e, 0, ?_, by simp [x]⟩
    positivity
  refine ⟨x, ?_, ?_, Or.inr ⟨d, s.last % d, hp, rfl⟩⟩
  · intro hx
    have hle : x ≤ e := Finset.le_sup (f := id) hx
    have hpow : e < 10 ^ e := Nat.lt_pow_self (by decide)
    have hscale : 10 ^ e ≤ x := by
      simpa [x] using Nat.mul_le_mul_right (10 ^ e) (show 1 ≤ 10 * d + s.last % d by omega)
    omega
  · intro h
    simpa [d, h] using prefix_leading hp

noncomputable def pick (s : State) : ℕ := by
  classical
  exact Nat.find (hasCandidate s)

lemma pick_candidate (s : State) : Candidate s (pick s) := by
  classical
  exact Nat.find_spec (hasCandidate s)

lemma pick_min {s : State} {x : ℕ} (h : Candidate s x) : pick s ≤ x := by
  classical
  exact Nat.find_min' (hasCandidate s) h

lemma candidate_pos {s : State} {x : ℕ} (h : Candidate s x) : 0 < x := by
  rcases h.2.2 with h | ⟨q, r, h, _⟩
  · exact h.1
  · have := prefix_large h
    omega

noncomputable def State.advance (s : State) : State where
  seen := insert (pick s) s.seen
  last := pick s
  required := if pick s < 10 then s.last % pick s else 0
  required_lt := by
    split
    · have := Nat.mod_lt s.last (candidate_pos (pick_candidate s))
      omega
    · omega

noncomputable def state : ℕ → State
  | 0 => ⟨{1}, 1, 0, by decide⟩
  | n + 1 => (state n).advance

noncomputable def seq (n : ℕ) : ℕ := (state n).last

lemma seq_zero : seq 0 = 1 := rfl

lemma seq_succ (n : ℕ) : seq (n + 1) = pick (state n) := rfl

lemma seq_candidate (n : ℕ) : Candidate (state n) (seq (n + 1)) :=
  pick_candidate (state n)

lemma required_succ (n : ℕ) :
    (state (n + 1)).required = if seq (n + 1) < 10 then seq n % seq (n + 1) else 0 :=
  rfl

lemma mem_seen {x n : ℕ} : x ∈ (state n).seen ↔ ∃ i ≤ n, seq i = x := by
  induction n with
  | zero => simp [state, seq_zero, eq_comm]
  | succ n ih =>
    change x ∈ insert (seq (n + 1)) (state n).seen ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = n + 1
      · exact Or.inl (he ▸ h).symm
      · exact Or.inr ⟨i, by omega, h⟩

lemma seq_injective : Function.Injective seq := by
  have h : ∀ i j, i < j → seq i ≠ seq j := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact (seq_candidate j).1 (mem_seen.mpr ⟨i, by omega, he⟩)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

lemma seq_valid : Valid seq := by
  refine ⟨seq_injective, ?_, ?_⟩
  · intro n
    cases n with
    | zero => simp [seq_zero]
    | succ n => exact candidate_pos (seq_candidate n)
  · intro n
    rcases (seq_candidate n).2.2 with ⟨_, hx, hr⟩ | h
    · have hneed : (state (n + 1)).required = seq n % seq (n + 1) := by
        rw [required_succ, if_pos hx]
      refine Or.inl ⟨hx, ?_⟩
      change 0 < seq n % seq (n + 1) at hr
      simpa only [hneed] using (seq_candidate (n + 1)).2.1 (hneed.symm ▸ Nat.ne_of_gt hr)
    · exact Or.inr h

lemma valid_admissible {a : ℕ → ℕ} (ha : Valid a) (n : ℕ) :
    Admissible (a n) (a (n + 1)) := by
  rcases ha.2.2 n with ⟨h, hl⟩ | hp
  · exact Or.inl ⟨ha.2.1 _, h, hl.1⟩
  · exact Or.inr hp

lemma valid_leading {a : ℕ → ℕ} (ha : Valid a) (n : ℕ)
    (h : a (n + 1) < 10) : Leading (a n % a (n + 1)) (a (n + 2)) := by
  rcases ha.2.2 n with ⟨_, hd⟩ | ⟨q, r, hp, _⟩
  · exact hd
  · have := prefix_large hp
    omega

lemma seq_earliest : Earliest seq := by
  refine ⟨seq_valid, ?_⟩
  intro a ha n h
  cases n with
  | zero =>
    rw [seq_zero]
    exact ha.2.1 0
  | succ n =>
    rw [seq_succ]
    apply pick_min
    refine ⟨?_, ?_, ?_⟩
    · intro hs
      obtain ⟨i, hi, he⟩ := mem_seen.mp hs
      have he' := (h i (by omega)).symm.trans he
      have := ha.1 he'
      omega
    · intro hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ k =>
        rw [required_succ] at hn ⊢
        have hk : seq (k + 1) < 10 := by
          by_contra! hh
          exact hn (if_neg (not_lt.mpr hh))
        rw [if_pos hk, h k (by omega), h (k + 1) (by omega)]
        exact valid_leading ha k (h (k + 1) (by omega) ▸ hk)
    · change Admissible (seq n) (a (n + 1))
      rw [h n (by omega)]
      exact valid_admissible ha n

lemma eventually_large (x : ℕ) : ∃ N : ℕ, ∀ n ≥ N, x < seq n := by
  have hf : (seq ⁻¹' Set.Iic x).Finite :=
    (Set.finite_Iic x).preimage seq_injective.injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have hle : n ≤ b := hb (show n ∈ seq ⁻¹' Set.Iic x from h)
  omega

lemma appears_if_often (x : ℕ)
    (h : ∀ N, ∃ n ≥ N, 10 ≤ seq n ∧ Admissible (seq n) x) :
    ∃ i, seq i = x := by
  by_contra! hx
  obtain ⟨N, hN⟩ := eventually_large x
  obtain ⟨n, hn, hlarge, ha⟩ := h (N + 1)
  have hneed : (state n).required = 0 := by
    cases n with
    | zero => rfl
    | succ n => rw [required_succ, if_neg (not_lt.mpr hlarge)]
  have hc : Candidate (state n) x := by
    refine ⟨?_, ?_, ha⟩
    · intro hs
      obtain ⟨i, _, he⟩ := mem_seen.mp hs
      exact hx i he
    · simp [hneed]
  have hle : seq (n + 1) ≤ x := pick_min hc
  exact (not_le_of_gt (hN (n + 1) (by omega))) hle

-- After a multi-digit term, every unused number beginning with 10 is admissible.
lemma prefix_ten_appears {x : ℕ} (h : Prefix 1 0 x) : ∃ i, seq i = x := by
  obtain ⟨B, hB⟩ := eventually_large 9
  apply appears_if_often
  intro N
  exact ⟨max N B, le_max_left _ _, hB _ (le_max_right _ _),
    Or.inr ⟨1, 0, h, Nat.mod_one _⟩⟩

-- A sufficiently large block beginning with 10 contains every residue modulo q.
lemma often_residue {q r : ℕ} (hr : r < q) (N : ℕ) :
    ∃ n ≥ N, 10 ≤ seq n ∧ seq n % q = r := by
  let B := (Finset.range N).sup seq
  let e := B + 2 * q
  let p : ℕ := 10 ^ e
  let base := 10 * p
  let x := q * (base / q + 1) + r
  have hpow : e < p := Nat.lt_pow_self (by omega)
  have hbase : p ≤ base := by omega
  have hmod : base % q < q := Nat.mod_lt _ (by omega)
  have hdiv := Nat.mod_add_div base q
  have hx : x = q * (base / q) + q + r := by simp [x, Nat.mul_add]
  have hgap : base ≤ x ∧ x - base < p := by
    dsimp [e] at hpow
    omega
  have hp : Prefix 1 0 x := by
    refine ⟨by omega, by omega, by omega, e, x - base, hgap.2, ?_⟩
    change x = base + (x - base)
    omega
  obtain ⟨n, hn⟩ := prefix_ten_appears hp
  refine ⟨n, ?_, ?_, ?_⟩
  · by_contra! h
    have hle : seq n ≤ B := Finset.le_sup (Finset.mem_range.mpr h)
    dsimp [e] at hpow
    omega
  · rw [hn]
    exact prefix_large hp
  · rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma seq_range (x : ℕ) : (∃ n, seq n = x) ↔ Allowed x := by
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl ⟨by rw [seq_zero]; omega, by rw [seq_zero]; omega⟩
    | succ n =>
      rcases (seq_candidate n).2.2 with ⟨hp, hl, _⟩ | ⟨q, r, hq, hr⟩
      · exact Or.inl ⟨hp, hl⟩
      · exact Or.inr ⟨q, r, hq, hr ▸ Nat.mod_lt _ hq.1⟩
  · intro ha
    rcases ha with ⟨hp, hl⟩ | ⟨q, r, hp, hr⟩
    · by_cases he : x = 1
      · exact ⟨0, seq_zero.trans he.symm⟩
      · apply appears_if_often
        intro N
        obtain ⟨n, hn, hlarge, hmod⟩ := often_residue (q := x) (r := 1) (by omega) N
        exact ⟨n, hn, hlarge, Or.inl ⟨hp, hl, by omega⟩⟩
    · apply appears_if_often
      intro N
      obtain ⟨n, hn, hlarge, hmod⟩ := often_residue hr N
      exact ⟨n, hn, hlarge, Or.inr ⟨q, r, hp, hmod⟩⟩

end DecimalRemainder

open DecimalRemainder

theorem OMA.solution : type_of% @OMA.S_oeis_a342158.main := by
  refine ⟨seq, ⟨seq_earliest, seq_range⟩, ?_⟩
  intro a ha
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (ha.1.2 seq seq_valid n ih)
      (seq_earliest.2 a ha.1.1 n (fun i hi => (ih i hi).symm))
