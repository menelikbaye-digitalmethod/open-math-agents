import OMAStatements.S_oeis_a084229

/-! The running total increases strictly and grows at most quadratically. A number
of digit sum three uses only three powers of ten, counted with multiplicity.
Hence a cubic bound is impossible if the sequence of visits is infinite. -/

namespace OMA.R_oeis_a084229_R1
open OMA.S_oeis_a084229

private def places : List ℕ → List ℕ
  | [] => []
  | d :: ds => List.replicate d 0 ++ (places ds).map Nat.succ

private lemma places_length (ds : List ℕ) : (places ds).length = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [places, ih]

private lemma places_lt (ds : List ℕ) (i : ℕ) (hi : i ∈ places ds) : i < ds.length := by
  induction ds generalizing i with
  | nil => simp [places] at hi
  | cons d ds ih =>
    simp only [places, List.mem_append, List.mem_replicate, List.mem_map] at hi
    rcases hi with ⟨_,rfl⟩ | ⟨j,hj,rfl⟩
    · simp
    · simpa using Nat.succ_lt_succ (ih j hj)

private lemma places_value (ds : List ℕ) :
    ((places ds).map (fun i => 10^i)).sum = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [places,List.map_append,List.map_replicate,List.map_map,List.sum_append,
      pow_zero,List.sum_replicate,nsmul_eq_mul,mul_one,Nat.ofDigits_cons]
    change d + ((places ds).map (fun i => 10^(i+1))).sum = _
    simp_rw [pow_succ, List.sum_map_mul_right, ih]
    omega

private lemma three_powers {x D : ℕ} (hx : x < 10^D) (hs : (Nat.digits 10 x).sum = 3) :
    ∃ t : Fin D × Fin D × Fin D, x = 10^t.1.val + 10^t.2.1.val + 10^t.2.2.val := by
  let ds := Nat.digits 10 x
  have len : (places ds).length = 3 := (places_length ds).trans hs
  obtain ⟨a,b,c,hp⟩ := List.length_eq_three.mp len
  have bound (i : ℕ) (hi : i ∈ [a,b,c]) : i < D :=
    (places_lt ds i (hp ▸ hi)).trans_le ((Nat.digits_length_le_iff (by decide) x).mpr hx)
  refine ⟨(⟨a,bound a (by simp)⟩,⟨b,bound b (by simp)⟩,⟨c,bound c (by simp)⟩),?_⟩
  have v := (places_value ds).trans (Nat.ofDigits_digits 10 x)
  rw [hp] at v
  simpa [add_assoc] using v.symm

private lemma digit_sum_le (x : ℕ) : (Nat.digits 10 x).sum ≤ x :=
  (Nat.sum_le_ofDigits (Nat.digits 10 x) (by decide : 1 ≤ 10)).trans_eq (Nat.ofDigits_digits 10 x)

private lemma digit_sum_pos {x : ℕ} (hx : 0 < x) : 0 < (Nat.digits 10 x).sum := by
  by_contra! h
  have no : places (Nat.digits 10 x) = [] := List.length_eq_zero_iff.mp (by
    rw [places_length]; omega)
  have v := (places_value (Nat.digits 10 x)).trans (Nat.ofDigits_digits 10 x)
  simp [no] at v
  omega

private lemma digit_sum_len (x : ℕ) : (Nat.digits 10 x).sum ≤ 9 * (Nat.digits 10 x).length := by
  have aux (l : List ℕ) (h : ∀ i ∈ l, i < 10) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons d l ih =>
      have h₁ := h d (by simp)
      have h₂ := ih (fun i hi => h i (by simp [hi]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact aux _ (fun _ h => Nat.digits_lt_base (by decide) h)

private abbrev total (n : ℕ) := (st n).2

private lemma total_pos (n : ℕ) : 0 < total (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      change 0 < total (n+2) + _
      exact Nat.add_pos_left ih _

private lemma total_increasing : StrictMono total := by
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    change total (n+2) < total (n+2) + _
    exact Nat.lt_add_of_pos_right (digit_sum_pos (total_pos (n+1)))

private lemma total_exp (n : ℕ) : total n < 10^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      change total (n+2) + (Nat.digits 10 (total (n+2))).sum < 10^((n+2+1)+1)
      rw [pow_succ]
      calc
        _ ≤ total (n+2) + total (n+2) := Nat.add_le_add_left (digit_sum_le _) _
        _ < 10^(n+2+1) + 10^(n+2+1) := Nat.add_lt_add ih ih
        _ = 10^(n+2+1) * 2 := (Nat.mul_two _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (by decide : 2 ≤ 10)

private lemma total_quad (n : ℕ) : total n ≤ 9*(n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      have len := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (total_exp (n+2))
      have h := digit_sum_len (total (n+2))
      change total (n+2) + _ ≤ _
      nlinarith

private lemma hit_index {k : ℕ} (h : b k = 3) :
    3 ≤ k ∧ (Nat.digits 10 (total (k-1))).sum = 3 := by
  match k with
  | 0 | 1 | 2 => contradiction
  | n+3 => exact ⟨by omega,h⟩

private lemma count_hits {N D : ℕ} (hi : (Set.ofPred (fun k => b k = 3)).Infinite)
    (bound : ∀ i < N, total (Nat.nth (fun k => b k = 3) i - 1) < 10^D) : N ≤ D^3 := by
  classical
  let f := Nat.nth (fun k => b k = 3)
  have hits (i : ℕ) : 3 ≤ f i ∧ (Nat.digits 10 (total (f i-1))).sum = 3 :=
    hit_index (Nat.nth_mem_of_infinite hi i)
  have data (i : Fin N) := three_powers (bound i i.isLt) (hits i).2
  choose g hg using data
  have inj : Function.Injective g := by
    intro i j eq
    have heq : total (f i-1) = total (f j-1) := by rw [hg i,hg j,eq]
    have idx := total_increasing.injective heq
    have h₁ := (hits i).1
    have h₂ := (hits j).1
    exact Fin.ext (Nat.nth_injective hi (show f i = f j by omega))
  simpa [pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective g inj

private lemma exponential_wins (u : ℕ) : (10*(u+10))^3 < 10^(u+10) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show u+1+10 = (u+10)+1 by omega, pow_succ 10 (u+10)]
    nlinarith only [ih, Nat.zero_le u, Nat.zero_le (u^2), Nat.zero_le (u^3)]

/-- If the list of visits is infinite, its indices cannot satisfy the conjectured cubic bound. -/
theorem infinite_excludes_bound (hi : (Set.ofPred (fun k => b k = 3)).Infinite) :
    ¬ (type_of% @OMA.S_oeis_a084229.main) := by
  rintro ⟨C, upper⟩
  obtain ⟨M, hM⟩ := exists_nat_gt C
  let t := M+10
  let N := 10^t
  have hN : 0 < N := by dsimp [N]; positivity
  have coeff : M ≤ N := by
    have v := Nat.lt_pow_self (n:=t) (by decide : 1 < 10)
    change M ≤ 10^t
    exact (show M ≤ t by dsimp [t]; omega).trans v.le
  have mainBound : a N ≤ M*N^3 := by
    have v := (div_le_iff₀ (by exact_mod_cast Nat.pow_pos hN (n:=3))).mp (upper N hN)
    exact_mod_cast v.trans (mul_le_mul_of_nonneg_right hM.le (by positivity))
  have high : N^4 < 10^(4*t+1) := by
    change (10^t)^4 < 10^(4*t+1)
    rw [← pow_mul, Nat.mul_comm t 4]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have visits (i : ℕ) (h : i < N) : Nat.nth (fun k => b k = 3) i ≤ N^4 := by
    calc
      _ ≤ a N := (Nat.nth_monotone hi) (show i ≤ N-1 by omega)
      _ ≤ M*N^3 := mainBound
      _ ≤ N*N^3 := Nat.mul_le_mul_right _ coeff
      _ = _ := by ring
  have limit (i : ℕ) (h : i < N) :
      total (Nat.nth (fun k => b k = 3) i - 1) < 10^(10*t) := by
    let k := Nat.nth (fun j => b j = 3) i
    have kp : 3 ≤ k := (hit_index (Nat.nth_mem_of_infinite hi i)).1
    have ki : k-1+1 ≤ 10^(4*t+1) := by
      have hh : k ≤ N^4 := visits i h
      omega
    calc
      total (k-1) ≤ 9*(k-1+1)^2 := total_quad _
      _ ≤ 9*(10^(4*t+1))^2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left ki 2)
      _ < 10^(2*(4*t+1)+1) := by
        rw [← pow_mul, Nat.mul_comm (4*t+1) 2, pow_succ]
        have xpos : 0 < (10:ℕ)^(2*(4*t+1)) := by positivity
        nlinarith only [xpos]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  have many := count_hits hi limit
  exact (Nat.not_lt_of_ge many) (exponential_wins M)

private lemma finite_gives_bound (hf : (Set.ofPred (fun k => b k = 3)).Finite) :
    type_of% @OMA.S_oeis_a084229.main := by
  have hr := (Nat.range_nth_of_finite hf)
  obtain ⟨M,hM⟩ := ((hf.insert 0).bddAbove)
  refine ⟨(M:ℝ),?_⟩
  intro n hn
  have hmem : a n ∈ Set.range (Nat.nth (fun k => b k = 3)) := ⟨n-1,rfl⟩
  rw [hr] at hmem
  have av : (a n : ℝ) ≤ M := by exact_mod_cast hM hmem
  apply (div_le_iff₀ (by positivity)).mpr
  exact av.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.one_le_pow 3 n hn))

/-- For the specified total enumeration, boundedness is equivalent to finitely many visits. -/
theorem bounded_iff_finite : (type_of% @OMA.S_oeis_a084229.main) ↔
    (Set.ofPred (fun k => b k = 3)).Finite :=
  ⟨fun h => Set.not_infinite.mp (fun inf => infinite_excludes_bound inf h), finite_gives_bound⟩

/-- Visits with a repeated power of ten, including a single digit equal to three. -/
def H1 : Prop := Set.Finite {k : ℕ | b k = 3 ∧
  ∃ i j : ℕ, (st (k-1)).2 = 2 * 10^i + 10^j}

/-- Visits whose running total has exactly three different nonzero decimal positions. -/
def H2 : Prop := Set.Finite {k : ℕ | b k = 3 ∧
  ∃ i j l : ℕ, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (st (k-1)).2 = 10^i + 10^j + 10^l}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084229.main := by
  intro repeated distinct
  apply bounded_iff_finite.mpr
  apply Set.Finite.subset (Set.Finite.union repeated distinct)
  intro k hk
  change b k = 3 at hk
  have hit := (hit_index hk).2
  have size := Nat.lt_base_pow_length_digits (m:=total (k-1)) (by decide : 1 < 10)
  obtain ⟨⟨i,j,l⟩, eq⟩ := three_powers size hit
  by_cases eij : i.val = j.val
  · exact Or.inl ⟨hk,i.val,l.val,by simpa [eij,two_mul] using eq⟩
  by_cases eil : i.val = l.val
  · exact Or.inl ⟨hk,i.val,j.val,by simpa [eil,two_mul,add_comm,add_left_comm,add_assoc] using eq⟩
  by_cases ejl : j.val = l.val
  · exact Or.inl ⟨hk,j.val,i.val,by simpa [ejl,two_mul,add_comm,add_left_comm,add_assoc] using eq⟩
  exact Or.inr ⟨hk,i.val,j.val,l.val,eij,eil,ejl,eq⟩

end OMA.R_oeis_a084229_R1
