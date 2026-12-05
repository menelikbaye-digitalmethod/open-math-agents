import OMAStatements.S_oeis_a096969

open OMA.S_oeis_a096969 Filter Topology

namespace A096969Proof

def move {n : ℕ} (p : Fin n × Fin n) (d : Fin 4) : ℕ × ℕ :=
  match d.val with
  | 0 => (p.1.val, p.2.val + 1)
  | 1 => (p.1.val, p.2.val - 1)
  | 2 => (p.1.val + 1, p.2.val)
  | _ => (p.1.val - 1, p.2.val)

lemma move_exists {n : ℕ} {p q : Fin n × Fin n} (h : GridAdj n p q) :
    ∃ d, move p d = (q.1.val, q.2.val) := by
  rcases h with ⟨he, hs | hs⟩ | ⟨he, hs | hs⟩
  · exact ⟨0, Prod.ext (congrArg Fin.val he) hs⟩
  · refine ⟨1, Prod.ext (congrArg Fin.val he) ?_⟩
    change p.2.val - 1 = q.2.val
    omega
  · exact ⟨2, Prod.ext hs (congrArg Fin.val he)⟩
  · refine ⟨3, Prod.ext ?_ (congrArg Fin.val he)⟩
    change p.1.val - 1 = q.1.val
    omega

lemma count_bound (n : ℕ) (hn : 0 < n) : a n ≤ 2 ^ (3 * n ^ 2) := by
  classical
  let P := {f : Fin (n ^ 2) ≃ Fin n × Fin n //
    ∀ i j : Fin (n ^ 2), j.val = i.val + 1 → GridAdj n (f i) (f j)}
  have steps (f : P) (i : Fin (n ^ 2)) :
      ∃ d, ∀ j : Fin (n ^ 2), j.val = i.val + 1 →
        move (f.val i) d = ((f.val j).1.val, (f.val j).2.val) := by
    by_cases h : i.val + 1 < n ^ 2
    · let j : Fin (n ^ 2) := ⟨i.val + 1, h⟩
      obtain ⟨d, hd⟩ := move_exists (f.property i j rfl)
      exact ⟨d, fun k hk => (Fin.ext hk : k = j) ▸ hd⟩
    · exact ⟨0, fun j hj => False.elim (h (hj ▸ j.isLt))⟩
  choose dir hdir using steps
  let start : Fin (n ^ 2) := ⟨0, by positivity⟩
  -- The initial cell and all successive moves recover the entire numbering.
  let code (f : P) := (f.val start, dir f)
  have hinj : Function.Injective code := by
    intro f g he
    have h₀ : f.val start = g.val start := congrArg Prod.fst he
    have hd : dir f = dir g := congrArg Prod.snd he
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact h₀
    | succ k ih =>
      let i : Fin (n ^ 2) := ⟨k, by omega⟩
      let j : Fin (n ^ 2) := ⟨k+1, hk⟩
      have hi : f.val i = g.val i := ih i.isLt
      have hf := hdir f i j rfl
      rw [hi, hd] at hf
      have eqv := hf.symm.trans (hdir g i j rfl)
      exact Prod.ext (Fin.ext (congrArg Prod.fst eqv)) (Fin.ext (congrArg Prod.snd eqv))
  calc
    a n ≤ n ^ 2 * 4 ^ (n ^ 2) := by
      simpa [a, P, sq, Fintype.card_prod, Fintype.card_fun, Nat.mul_assoc] using
        (Fintype.card_le_of_injective code hinj)
    _ ≤ 2 ^ (n ^ 2) * 4 ^ (n ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ = 2 ^ (3 * n ^ 2) := by
      rw [← mul_pow, pow_mul]
      norm_num

-- Each of the last m factors of (2m)! is at least 2^192.
lemma factorial_bound (m : ℕ) (hm : 2 ^ 192 ≤ m) :
    2 ^ (192 * m) ≤ (2 * m).factorial := by
  calc
    2 ^ (192 * m) = (2 ^ 192) ^ m := pow_mul _ _ _
    _ ≤ (m + 1) ^ m := Nat.pow_le_pow_left (by omega) _
    _ ≤ m.factorial * (m + 1) ^ m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (2 * m).factorial := by
      rw [two_mul]
      exact Nat.factorial_mul_pow_le_factorial

lemma upper (m : ℕ) (hm : 2 ^ 192 ≤ m) :
    Real.logb ((2*m).factorial : ℝ) (a (2*m)) ≤ (m : ℝ)/16 := by
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity : 0 < 2 ^ 192) hm
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hmpos
  by_cases hz : a (2*m) = 0
  · rw [hz, Nat.cast_zero, Real.logb_zero]
    positivity
  have ha : 0 < (a (2*m) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hc : (a (2*m) : ℝ) ≤ (2 : ℝ) ^ (3 * (2*m)^2) := by
    exact_mod_cast count_bound (2*m) (by positivity)
  have hf : (2 : ℝ) ^ (192*m) ≤ ((2*m).factorial : ℝ) := by
    exact_mod_cast factorial_bound m hm
  have hnum := Real.log_le_log ha hc
  have hden := Real.log_le_log (by positivity) hf
  rw [Real.log_pow] at hnum hden
  push_cast at hnum hden
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log ((2*m).factorial : ℝ) := lt_of_lt_of_le (by positivity) hden
  rw [Real.logb, div_le_iff₀ hpos]
  calc
    Real.log (a (2*m)) ≤ 3 * (2*(m : ℝ))^2 * Real.log 2 := hnum
    _ = (m : ℝ)/16 * (192*m * Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

end A096969Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096969.main) := by
  rintro ⟨c, hc, _, ht⟩
  let L (n : ℕ) := Real.logb (n.factorial : ℝ) (a n)
  have hinc : ∀ᶠ n : ℕ in atTop, (1:ℝ)/14 < L (n+1) - L n :=
    ht.eventually_const_lt (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hinc
  let m := max N (2 ^ 192)
  have hm : 2 ^ 192 ≤ m := le_max_right _ _
  have hNm : N ≤ m := le_max_left _ _
  -- Accumulate the lower bound on increments over the interval from m to 2m.
  have hsum (k : ℕ) : L m + (k : ℝ)/14 ≤ L (m+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hN (m+k) (by omega)
      rw [Nat.cast_succ]
      change L m + ((k : ℝ) + 1)/14 ≤ L (m+k+1)
      linarith
  have hnonneg : 0 ≤ L m :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hlow := hsum m
  rw [← two_mul] at hlow
  have hu : L (2*m) ≤ (m : ℝ)/16 := A096969Proof.upper m hm
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity : 0 < 2 ^ 192) hm
  have : 0 < (m : ℝ) := by exact_mod_cast hmpos
  linarith
