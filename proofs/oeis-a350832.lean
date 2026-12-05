import OMAStatements.S_oeis_a350832

namespace OMA.P_oeis_a350832

open OMA.S_oeis_a350832

private theorem primeDigit (b : ℕ) (hb : b < 10) (h : b ≠ 0) :
    ∃ d : ℕ, d ≠ 0 ∧ d < 10 ∧ P (10 * b + d) := by
  interval_cases b <;> first | contradiction | exact ⟨1, by decide, by decide, by unfold P; decide⟩ |
    exact ⟨3, by decide, by decide, by unfold P; decide⟩ | exact ⟨7, by decide, by decide, by unfold P; decide⟩

private theorem twoDigits {d e : ℕ} (hd : d ≠ 0) (hd' : d < 10) (he : e < 10) :
    Nat.digits 10 (e + 10 * d) = [e, d] := by
  rw [Nat.digits_add 10 (by decide) _ _ he (Or.inr hd), Nat.digits_of_lt _ _ hd hd']

private theorem prefixBounds {m : ℕ} (hm : m ≠ 0) :
    (firstTwo m).1 ≠ 0 ∧ (firstTwo m).1 < 10 ∧ (firstTwo m).2 < 10 := by
  have hbound (i : ℕ) : ((Nat.digits 10 m).reverse.getD i 0) < 10 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (Nat.digits 10 m).reverse[i]? with
    | some d =>
      exact Nat.digits_lt_base (by decide : 1 < 10)
        (List.mem_reverse.mp (List.mem_of_getElem? h))
    | none => decide
  refine ⟨?_, hbound 0, hbound 1⟩
  change (Nat.digits 10 m).reverse.getD 0 0 ≠ 0
  rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, List.head?_reverse,
    List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)]
  exact Nat.getLast_digit_ne_zero 10 hm

private theorem arbitrarilyLarge {d e u v : ℕ}
    (hd : d ≠ 0) (hd' : d < 10) (he : e < 10)
    (hu : u ≠ 0) (hu' : u < 10) (hv' : v < 10) (k : ℕ) :
    ∃ y : ℕ, k < y ∧ 9 < y ∧ firstTwo y = (d, e) ∧ y / 10 % 10 = u ∧ y % 10 = v := by
  let t := 10 ^ k * (e + 10 * d)
  let y := v + 10 * (u + 10 * t)
  have ht : 10 ^ k ≤ t := by
    dsimp [t]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hy : v + 10 * u + 10 ^ (2 + k) * (e + 10 * d) = y := by
    simp only [pow_add, t, y]
    ring
  have hdigits : Nat.digits 10 y = [v, u] ++ List.replicate k 0 ++ [e, d] := by
    have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := k)
      (m := e + 10 * d) (n := v + 10 * u) (by decide) (by omega)
    rw [twoDigits hu hu' hv', twoDigits hd hd' he] at h
    change _ = Nat.digits 10 (v + 10 * u + 10 ^ (2 + k) * (e + 10 * d)) at h
    rw [hy] at h
    exact h.symm
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : k < 10 ^ k := Nat.lt_pow_self (by decide)
    dsimp [y]
    omega
  · dsimp [y]
    omega
  · simp [firstTwo, hdigits, List.reverse_append]
  · simp [y, Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hv', Nat.mod_eq_of_lt hu']
  · simp [y, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv']

private def color (x : ℕ) : Fin 10 × Fin 10 :=
  (⟨x / 10 % 10, Nat.mod_lt _ (by decide)⟩, ⟨x % 10, Nat.mod_lt _ (by decide)⟩)

private theorem sameColor {x y : ℕ} (h : color x = color y) (m : ℕ) :
    Adj x m ↔ Adj y m := by
  have h₁ := congrArg (fun c : Fin 10 × Fin 10 => c.1.val) h
  have h₂ := congrArg (fun c : Fin 10 × Fin 10 => c.2.val) h
  simp only [Adj, show x / 10 % 10 = y / 10 % 10 from h₁,
    show x % 10 = y % 10 from h₂]

private def valid (x : ℕ) : Prop := 9 < x ∧ x % 10 ≠ 0 ∧ x / 10 % 10 ≠ 0

private theorem successors {x u v : ℕ} (hx : valid x)
    (hu : u ≠ 0) (hu' : u < 10) (hv : v ≠ 0) (hv' : v < 10) :
    {y : ℕ | valid y ∧ Adj x y ∧ y / 10 % 10 = u ∧ y % 10 = v}.Infinite := by
  obtain ⟨d, hd, hd', hp⟩ := primeDigit _ (Nat.mod_lt _ (by decide)) hx.2.2
  obtain ⟨e, he, he', hq⟩ := primeDigit _ (Nat.mod_lt _ (by decide)) hx.2.1
  intro hfin
  obtain ⟨k, hk⟩ := hfin.bddAbove
  obtain ⟨y, hky, hy, hf, hyu, hyv⟩ := arbitrarilyLarge hd hd' he' hu hu' hv' k
  apply (not_le_of_gt hky) (hk (a := y) ⟨⟨hy, hyv ▸ hv, hyu ▸ hu⟩, Or.inl ?_, hyu, hyv⟩)
  simpa only [hf] using And.intro hp hq

private noncomputable def current (n : ℕ) := (terms n).getLastD 0

private def eligible (n : ℕ) : Set ℕ :=
  {m | valid m ∧ m ∉ terms n ∧ Adj (current n) m}

private theorem step (n : ℕ) : terms (n+1) = terms n ++ [sInf (eligible n)] := by
  rw [terms]
  simp only [eligible, valid, current, and_assoc]

private theorem currentStep (n : ℕ) : current (n+1) = sInf (eligible n) := by
  simp [current, step]

private theorem available {n : ℕ} (h : valid (current n)) : (eligible n).Nonempty := by
  classical
  obtain ⟨y, hy, hy'⟩ := (successors h (u := 1) (v := 1)
    (by decide) (by decide) (by decide) (by decide)).exists_notMem_finset (terms n).toFinset
  exact ⟨y, hy.1, fun hm => hy' (List.mem_toFinset.mpr hm), hy.2.1⟩

private theorem currentValid (n : ℕ) : valid (current n) := by
  induction n with
  | zero =>
    change 9 < 11 ∧ 11 % 10 ≠ 0 ∧ 11 / 10 % 10 ≠ 0
    decide
  | succ n ih =>
    rw [currentStep]
    exact (csInf_mem (available ih) : sInf (eligible n) ∈ eligible n).1

private theorem chosen (n : ℕ) : current (n+1) ∈ eligible n := by
  rw [currentStep]
  exact csInf_mem (available (currentValid n))

private theorem termsMono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction h with
  | refl => exact fun _ hm => hm
  | step _ ih =>
    rw [step]
    exact fun _ hm => List.mem_append_left _ (ih hm)

private theorem currentMem (n : ℕ) : current n ∈ terms n := by
  cases n with
  | zero => simp [current, terms]
  | succ n => rw [currentStep, step]; simp

private theorem currentInjective : Function.Injective current := by
  have hne {i j : ℕ} (h : i < j) : current j ≠ current i := by
    cases j with
    | zero => omega
    | succ j =>
      intro heq
      exact (chosen j).2.1 (heq ▸ termsMono (Nat.le_of_lt_succ h) (currentMem i))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hne hij h.symm).elim
  · exact hij
  · exact (hne hji h).elim

-- If a candidate is missed, each visit to a compatible color consumes a distinct value at most that candidate.
private theorem takesEligible {c : Fin 10 × Fin 10}
    (hc : {n : ℕ | color (current n) = c}.Infinite)
    {x m : ℕ} (hx : color x = c) (hm : valid m) (ha : Adj x m) :
    ∃ n, current n = m := by
  by_contra! h
  have hmiss (n : ℕ) : m ∉ terms n := by
    induction n with
    | zero => simpa [terms, current] using Ne.symm (h 0)
    | succ n ih => rw [step, ← currentStep]; simp [ih, Ne.symm (h (n+1))]
  have hInf := hc.image (f := fun n => current (n+1))
    (fun _ _ _ _ heq => Nat.succ.inj (currentInjective heq))
  apply hInf
  refine (Set.finite_le_nat m).subset ?_
  rintro _ ⟨n, hn, rfl⟩
  change current (n+1) ≤ m
  rw [currentStep]
  exact csInf_le' (s := eligible n) ⟨hm, hmiss n, (sameColor (hn.trans hx.symm) m).2 ha⟩

-- The infinitely recurring color supplies arbitrarily large successors with any valid suffix.
private theorem recurrent {x : ℕ} (hx : valid x) :
    {n : ℕ | color (current n) = color x}.Infinite := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (color ∘ current)
  have hInf : {n : ℕ | color (current n) = c}.Infinite := Set.infinite_coe_iff.mp hc
  obtain ⟨i, hi, _⟩ := hInf.exists_gt 0
  have hs := successors (currentValid i) hx.2.2 (Nat.mod_lt _ (by decide)) hx.2.1
    (Nat.mod_lt _ (by decide))
  refine fun hfin => hs ((hfin.image current).subset ?_)
  intro y hy
  obtain ⟨n, hn⟩ := takesEligible hInf hi hy.1 hy.2.1
  refine ⟨n, ?_, hn⟩
  change color (current n) = color x
  rw [hn]
  exact Prod.ext (Fin.ext hy.2.2.1) (Fin.ext hy.2.2.2)

theorem solution : type_of% @OMA.S_oeis_a350832.main := by
  intro m hm hsecond htens hunits
  obtain ⟨hfirst, hfirst', hsecond'⟩ := prefixBounds (m := m) (by omega)
  obtain ⟨u, hu, hu', hp⟩ := primeDigit _ hfirst' hfirst
  obtain ⟨v, hv, hv', hq⟩ := primeDigit _ hsecond' hsecond
  let x := v + 10 * u
  have hxu : x / 10 % 10 = u := by
    simp [x, Nat.add_mul_div_left, Nat.div_eq_of_lt hv', Nat.mod_eq_of_lt hu']
  have hxv : x % 10 = v := by
    simp [x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv']
  have hx : valid x := ⟨by dsimp [x]; omega, hxv ▸ hv, hxu ▸ hu⟩
  have ha : Adj x m := Or.inr (by simpa only [hxu, hxv] using And.intro hp hq)
  obtain ⟨n, hn⟩ := takesEligible (recurrent hx) rfl ⟨by omega, hunits, htens⟩ ha
  exact ⟨n + 1, by omega, by simpa [a, current] using hn⟩

end OMA.P_oeis_a350832

theorem OMA.solution : type_of% @OMA.S_oeis_a350832.main :=
  OMA.P_oeis_a350832.solution
