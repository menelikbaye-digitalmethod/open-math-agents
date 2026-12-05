import OMAStatements.S_oeis_a118514

namespace ReverseAddTwo

open OMA.S_oeis_a118514

private structure Word (m : ℕ) where
  ds : List ℕ
  len : ds.length = m
  legal : ∀ d ∈ ds, d < 10

private def Word.val (x : Word m) := Nat.ofDigits 10 x.ds

private def Word.rev (x : Word m) : Word m :=
  ⟨x.ds.reverse, by simp [x.len], by simpa using x.legal⟩

@[simp] private theorem Word.rev_rev (x : Word m) : x.rev.rev = x := by
  cases x; simp [Word.rev]

private theorem Word.lt (x : Word m) : x.val < 10 ^ m := by
  simpa [Word.val, x.len] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) x.legal

private theorem Word.inj {x y : Word m} (h : x.val = y.val) : x = y := by
  have := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) (x.len.trans y.len.symm)
    x.legal y.legal h
  cases x; cases y; congr

private def wordOf (m n : ℕ) (h : n < 10 ^ m) : Word m where
  ds := Nat.digits 10 n ++ List.replicate (m - (Nat.digits 10 n).length) 0
  len := by
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 h
    simp; omega
  legal := by
    intro d hd
    simp only [List.mem_append, List.mem_replicate] at hd
    rcases hd with h | ⟨_,rfl⟩
    · exact Nat.digits_lt_base (by decide) h
    · decide

@[simp] private theorem wordOf_val (h : n < 10 ^ m) : (wordOf m n h).val = n := by
  simp [Word.val, wordOf, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

private def Word.comp (x : Word m) : Word m :=
  ⟨x.ds.map (9 - ·), by simp [x.len], by simp; omega⟩

private theorem compl_digits (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 (l.map (9 - ·)) + Nat.ofDigits 10 l + 1 = 10 ^ l.length ∧
    (l.map (9 - ·)).sum + l.sum = 9 * l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => hl i (by simp [hi]))
    have := hl d (by simp)
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, List.sum_cons, pow_succ]
    omega

private theorem Word.comp_val (x : Word m) : x.comp.val + x.val + 1 = 10 ^ m := by
  simpa [Word.comp, Word.val, x.len] using (compl_digits x.ds x.legal).1

@[simp] private theorem Word.comp_rev (x : Word m) : x.comp.rev = x.rev.comp := by
  cases x; simp [Word.rev, Word.comp, List.map_reverse]

private theorem not_self_comp (x : Word (2 * k + 1)) : x ≠ x.rev.comp := by
  intro he
  have e := congrArg (fun w => w.ds.sum) he
  have s := (compl_digits x.rev.ds x.rev.legal).2
  change x.ds.sum = (x.ds.reverse.map (9 - ·)).sum at e
  simp only [Word.rev, List.sum_reverse, List.length_reverse, x.len] at s
  omega

private inductive Pairs {m : ℕ} : Word m → Word m → Prop
  | nil (x) : Pairs x x
  | cons {x y z w : Word m} (h₁ : y.val = x.rev.val + 1) (h₂ : z.val = y.rev.val + 1)
      (rest : Pairs z w) : Pairs x w

private theorem pairs_snoc {x y z w : Word m} (h : Pairs x y)
    (ha : z.val = y.rev.val + 1) (hb : w.val = z.rev.val + 1) : Pairs x w := by
  induction h with
  | nil => exact .cons ha hb (.nil _)
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ (ih ha)

private theorem mirror_edge {x y : Word m} (h : y.val = x.rev.val + 1) :
    x.rev.comp.val = y.rev.comp.rev.val + 1 := by
  have a := x.rev.comp_val
  have b := y.comp_val
  simp only [Word.comp_rev, Word.rev_rev]
  omega

private theorem pairs_no_mirror {x y : Word (2 * k + 1)} (h : Pairs x y) :
    y ≠ x.rev.comp := by
  -- NOTE: Strip one edge at each end of an even walk. An odd-width
  -- decimal word cannot equal its reversed nines' complement.
  suffices ∀ (a b : Word (2*k+1)) (r : Pairs a b), b ≠ a.rev.comp from this x y h
  intro a b r
  have aux : ∀ (n : ℕ) (v : ℕ → Word (2*k+1)),
      (∀ i < 2*n, (v (i+1)).val = (v i).rev.val + 1) →
      v (2*n) ≠ (v 0).rev.comp := by
    intro n
    induction n with
    | zero => intro v _; exact not_self_comp _
    | succ n ih =>
      intro v edges eq
      have e := mirror_edge (edges 0 (by omega))
      have last := edges (2*n+1) (by omega)
      have endeq : v (2*n+1) = (v 1).rev.comp := by
        apply_fun Word.rev using (fun _ _ he => by simpa using congrArg Word.rev he)
        apply Word.inj
        rw [show 2*(n+1) = 2*n+1+1 by omega] at eq
        rw [eq] at last
        exact Nat.add_right_cancel (last.symm.trans e)
      exact ih (fun i => v (i+1)) (fun i hi => edges (i+1) (by omega)) endeq
  obtain ⟨n,v,first,last,edges⟩ : ∃ (n : ℕ) (v : ℕ → Word (2*k+1)), v 0 = a ∧ v (2*n) = b ∧
      ∀ i < 2*n, (v (i+1)).val = (v i).rev.val + 1 := by
    induction r with
    | nil x => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
    | @cons x y z w h₁ h₂ _ ih =>
      obtain ⟨n,v,hv,hw,h⟩ := ih
      let u : ℕ → Word _ | 0 => x | 1 => y | i+2 => v i
      refine ⟨n+1,u,rfl,?_,?_⟩
      · simpa [show 2*(n+1) = 2*n+2 by omega, u] using hw
      · intro i hi
        match i with
        | 0 => exact h₁
        | 1 => simpa [u,hv] using h₂
        | j+2 => exact h j (by omega)
  simpa [first,last] using aux n v edges

private def zeros (m : ℕ) : Word m := wordOf m 0 (by positivity)

@[simp] private theorem zeros_val (m : ℕ) : (zeros m).val = 0 := by simp [zeros]

@[simp] private theorem zeros_rev (m : ℕ) : (zeros m).rev = zeros m := by
  apply Word.inj
  simp [zeros, Word.rev, Word.val, wordOf, Nat.digits_zero, Nat.ofDigits_replicate_zero]

private theorem room {x : Word (2*k+1)} (p : Pairs (zeros _) x) :
    x.rev.val + 1 < 10^(2*k+1) := by
  by_contra! h
  have hx := x.rev.lt
  have hz := (zeros (2*k+1)).comp_val
  simp only [zeros_val] at hz
  have eq : x.rev = (zeros _).comp := Word.inj (by omega)
  have eq' := congrArg Word.rev eq
  simp only [Word.rev_rev, Word.comp_rev, zeros_rev] at eq'
  exact pairs_no_mirror p (by simpa using eq')

private def pack (a : ℕ) (x : Word m) (b : ℕ) := a * (10 * 10^m) + 10 * x.val + b

private theorem fold_value (l : List ℕ) (a : ℕ) :
    l.foldl (fun v d => v*10+d) a = 10^l.length*a + Nat.ofDigits 10 l.reverse := by
  induction l generalizing a with
  | nil => simp
  | cons d l ih =>
    rw [List.foldl_cons, ih, Nat.ofDigits_reverse_cons]
    simp only [List.length_cons, pow_succ]
    ring

private theorem pack_eq (a : ℕ) (x : Word m) (b : ℕ) :
    Nat.ofDigits 10 (b :: (x.ds ++ [a])) = pack a x b := by
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil,
    pack, Word.val, x.len]
  ring

private theorem step_pack {a b : ℕ} (x : Word m) (ha : 0 < a) (ha' : a < 10)
    (hb : b < 10) : step (pack a x b) = pack b x.rev (a+2) := by
  rw [step, rev10, ← pack_eq, Nat.digits_ofDigits]
  · rw [fold_value]
    have h : Nat.ofDigits 10 (a :: (x.rev.ds ++ [b])) + 2 = pack b x.rev a + 2 :=
      congrArg (· + 2) (pack_eq b x.rev a)
    simpa [List.reverse_cons, Word.rev, List.append_assoc, pack, Nat.add_assoc] using h
  · decide
  · intro d hd
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | h | rfl
    · exact hb
    · exact x.legal _ h
    · exact ha'
  · simp [Nat.ne_of_gt ha]

private theorem small_step {n m : ℕ} (hn : n < 10 * 10^m) :
    step n < 10 * 10^m + 2 := by
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) n (k := m+1)).2
    (by simpa [pow_succ, Nat.mul_comm] using hn)
  have bound := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
    (l := (Nat.digits 10 n).reverse) (by simpa using (fun d hd => Nat.digits_lt_base
      (m := n) (by decide : 1 < 10) (d := d) hd))
  simp only [List.length_reverse] at bound
  have powle := Nat.pow_le_pow_right (by decide : 0 < 10) len
  rw [pow_succ, Nat.mul_comm] at powle
  simp [step, rev10, fold_value]
  omega

private abbrev Middle (k : ℕ) := Word (2*k+1)

private inductive Safe (k : ℕ) : ℕ → Prop
  | small {n} (h : n < 10 * 10^(2*k+1)) : Safe k n
  | power : Safe k (pack 1 (zeros (2*k+1)) 0)
  | diag (x : Middle k) (p : Pairs (zeros _) x) (i : ℕ) (hi : i < 5) :
      Safe k (pack (2*i+1) x (2*i+1))
  | off (x : Middle k) (p : Pairs (zeros _) x) (i : ℕ) (hi : i < 4) :
      Safe k (pack (2*i+1) x.rev (2*i+3))
  | carry (x y : Middle k) (p : Pairs (zeros _) x) (h : y.val = x.rev.val + 1) :
      Safe k (pack 9 y 1)
  | evenDiag (i : ℕ) (hi : i < 4) : Safe k (pack (2*i+2) (zeros (2*k+1)) (2*i+1))
  | evenOff (i : ℕ) (hi : i < 3) : Safe k (pack (2*i+1) (zeros (2*k+1)) (2*i+4))
  | last (x : Middle k) : Safe k (pack 7 x 0)

private theorem safe_step {k n : ℕ} (hs : Safe k n) : Safe k (step n) := by
  let M := 10^(2*k+1)
  have hm : 10 ≤ M := by
    dsimp [M]; rw [pow_succ]; have : 0 < 10^(2*k) := by positivity
    omega
  cases hs with
  | small h =>
    have h' := small_step h
    by_cases a : step n < 10*M
    · exact .small a
    by_cases b : step n = 10*M
    · simpa [pack, b, M] using Safe.power (k := k)
    · have e : step n = 10*M+1 := by change step n < 10*M+2 at h'; omega
      simpa [pack, e, M] using Safe.diag (zeros (2*k+1)) (.nil _) 0 (by decide)
  | power =>
    rw [step_pack _ (by decide) (by decide) (by decide)]
    apply Safe.small
    simp only [zeros_rev, zeros_val, pack, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
    change 3 < 10*M; omega
  | diag x p i hi =>
    rw [step_pack _ (by omega) (by omega) (by omega)]
    by_cases h : i < 4
    · exact .off x p i h
    have e : i = 4 := by omega
    subst i
    let y := wordOf _ _ (room p)
    have hy : y.val = x.rev.val+1 := by simp [y]
    convert Safe.carry x y p hy using 1
    simp only [pack, hy]; omega
  | off x p i hi =>
    rw [step_pack _ (by omega) (by omega) (by omega), Word.rev_rev]
    convert Safe.diag x p (i+1) (by omega) using 1
    congr 1
  | carry x y p hy =>
    rw [step_pack _ (by decide) (by decide) (by decide)]
    by_cases h : y.rev.val+1 < 10^(2*k+1)
    · let z := wordOf _ _ h
      have hz : z.val = y.rev.val+1 := by simp [z]
      convert Safe.diag z (pairs_snoc p hy hz) 0 (by decide) using 1
      simp only [pack,hz]; omega
    · have hy' := y.rev.lt
      convert Safe.evenDiag (k := k) 0 (by decide) using 1
      simp only [pack, zeros_val]; omega
  | evenDiag i hi =>
    rw [step_pack _ (by omega) (by omega) (by omega), zeros_rev]
    by_cases h : i < 3
    · exact .evenOff i h
    have e : i = 3 := by omega
    subst i
    let u := wordOf (2*k+1) 1 (by change 1 < M; omega)
    convert Safe.last u using 1
    simp [pack,u]
  | evenOff i hi =>
    rw [step_pack _ (by omega) (by omega) (by omega), zeros_rev]
    convert Safe.evenDiag (k := k) (i+1) (by omega) using 1
    congr 1
  | last x =>
    rw [step_pack _ (by decide) (by decide) (by decide)]
    apply Safe.small
    have hx := x.rev.lt
    simp only [pack, Nat.zero_mul, Nat.zero_add]; omega

private theorem pack_bound {a b : ℕ} (x : Word m) (ha : a ≤ 9) (hb : b ≤ 9) :
    pack a x b < 100 * 10^m := by
  have := Nat.mul_le_mul_right (10*10^m) ha
  have := x.lt
  unfold pack; omega

private theorem safe_bound {k n : ℕ} (hs : Safe k n) : n < 100 * 10^(2*k+1) := by
  cases hs with
  | small h => omega
  | _ => apply pack_bound <;> omega

private theorem cycle (n : ℕ) : ∃ t s : ℕ, 0 < s ∧ iterStep (t+s) n = iterStep t n := by
  have init : Safe n n := by
    apply Safe.small
    have h : 2*n+1 < 10^(2*n+1) := Nat.lt_pow_self (by decide)
    omega
  have stay (j : ℕ) : Safe n (iterStep j n) := by
    induction j with
    | zero => exact init
    | succ j ih => exact safe_step ih
  obtain ⟨i,j,hij,e⟩ := (Set.finite_Iio (100*10^(2*n+1))).exists_lt_map_eq_of_forall_mem
    (f := fun j => iterStep j n) (fun j => safe_bound (stay j))
  exact ⟨i,j-i,by omega,by simpa [Nat.add_sub_of_le hij.le] using e.symm⟩

end ReverseAddTwo

theorem OMA.solution : type_of% @OMA.S_oeis_a118514.main := ReverseAddTwo.cycle
