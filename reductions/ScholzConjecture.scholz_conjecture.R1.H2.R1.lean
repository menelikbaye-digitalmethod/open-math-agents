import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1

-- Reduction ScholzConjecture.scholz_conjecture.R1.H2.R1
-- of step ScholzConjecture.scholz_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Binary-concatenation doubling reduction and star-chain lifting for `ScholzConjecture.scholz_conjecture.R1.H2`

We unconditionally eliminate every regular even integer `n = 2 * m` satisfying
`additionChainLength (2 * m) = additionChainLength m + 1` from the open non-star-chain case of
Scholz's conjecture:
1. **Doubling step bound (`additionChainLength_two_mul_le`):** for every `m > 0`,
   `additionChainLength (2 * m) ≤ additionChainLength m + 1`.
2. **Binary-concatenation bound (`additionChainLength_two_pow_sub_one_two_mul`):** for every
   `m > 0`, starting from an optimal chain for `2 ^ m - 1`, `m` doublings followed by one addition
   of `2 ^ m - 1` reach `2 ^ m * (2 ^ m - 1) + (2 ^ m - 1) = 2 ^ (2 * m) - 1`, proving
   `additionChainLength (2 ^ (2 * m) - 1) ≤ additionChainLength (2 ^ m - 1) + m + 1`.
3. **Star-chain lifting (`star_chain_two_mul`):** if `additionChainLength (2 * m) = additionChainLength m + 1`
   and `m` admits an optimal star chain, then appending `2 * m = m + m` yields an optimal star chain
   for `2 * m`.
4. **Strong-induction elimination (`main`):** every even `n = 2 * m` with
   `additionChainLength (2 * m) = additionChainLength m + 1` reduces to `m`, leaving only:
   - `H1`: odd `n` with no optimal star chain;
   - `H2`: doubling-drop even integers `n = 2 * m` (`additionChainLength (2 * m) ≤ additionChainLength m`)
     with no optimal star chain.
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1

private theorem le_of_mem_of_getLast?_eq_some {c : List ℕ} {m x : ℕ}
    (hsorted : c.Pairwise (· < ·)) (hlast : c.getLast? = some m) (hx : x ∈ c) :
    x ≤ m := by
  induction c generalizing x with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hx
      omega
    | cons b t' =>
      have hlast' : (b :: t').getLast? = some m := by simpa using hlast
      have hsorted' : (b :: t').Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
      rcases List.mem_cons.mp hx with rfl | hxt
      · have hb_le : b ≤ m := ih hsorted' hlast' (List.mem_cons_self ..)
        have hab : x < b := (List.pairwise_cons.mp hsorted).1 b (List.mem_cons_self ..)
        omega
      · exact ih hsorted' hlast' hxt

private theorem append_sum_chain {c : List ℕ} {m y z : ℕ}
    (hc : IsAdditionChain c) (hlast : c.getLast? = some m)
    (hy : y ∈ c) (hz : z ∈ c) (hlt : m < y + z) :
    IsAdditionChain (c ++ [y + z]) := by
  obtain ⟨hhead, hsorted, hsum⟩ := hc
  have hne : c ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  refine ⟨?_, ?_, ?_⟩
  · cases c with
    | nil => exact absurd rfl hne
    | cons a t => simpa using hhead
  · rw [List.pairwise_append]
    refine ⟨hsorted, List.pairwise_singleton _ _, fun x hx w hw => ?_⟩
    rw [List.mem_singleton] at hw
    subst hw
    exact lt_of_le_of_lt (le_of_mem_of_getLast?_eq_some hsorted hlast hx) hlt
  · intro x hx hx1
    rcases List.mem_append.mp hx with hxc | hxw
    · obtain ⟨a, ha, b, hb, rfl⟩ := hsum x hxc hx1
      exact ⟨a, List.mem_append_left _ ha, b, List.mem_append_left _ hb, rfl⟩
    · rw [List.mem_singleton] at hxw
      exact ⟨y, List.mem_append_left _ hy, z, List.mem_append_left _ hz, hxw⟩

private theorem additionChainSteps_nonempty_of_pos : ∀ n : ℕ, 0 < n → (additionChainSteps n).Nonempty
  | 0, h => by omega
  | 1, _ => ⟨0, [1], by decide, rfl, rfl⟩
  | n + 2, _ => by
    obtain ⟨r, c, hc, hlast, hlen⟩ := additionChainSteps_nonempty_of_pos (n + 1) (by omega)
    have h1mem : 1 ∈ c := by
      cases c with
      | nil => simp [IsAdditionChain] at hc
      | cons a t =>
        have ha : a = 1 := by simpa using hc.1
        subst ha; exact List.mem_cons_self ..
    have hnmem : n + 1 ∈ c := List.mem_of_getLast? hlast
    have hc' : IsAdditionChain (c ++ [n + 1 + 1]) :=
      append_sum_chain hc hlast hnmem h1mem (by omega)
    refine ⟨r + 1, c ++ [n + 1 + 1], hc', ?_, ?_⟩
    · simp
    · simp [hlen]

private theorem exists_optimal_chain {n : ℕ} (hn : 0 < n) :
    ∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some n ∧
      c.length = additionChainLength n + 1 :=
  Nat.sInf_mem (additionChainSteps_nonempty_of_pos n hn)

private theorem additionChainLength_two_mul_le {m : ℕ} (hm : 0 < m) :
    additionChainLength (2 * m) ≤ additionChainLength m + 1 := by
  obtain ⟨c, hc, hlast, hlen⟩ := exists_optimal_chain hm
  have hmem : m ∈ c := List.mem_of_getLast? hlast
  have hc' : IsAdditionChain (c ++ [m + m]) :=
    append_sum_chain hc hlast hmem hmem (by omega)
  refine additionChainLength_le (c ++ [m + m]) hc' ?_ ?_
  · simp [two_mul]
  · simp [hlen]

private theorem doubling_extension {c : List ℕ} {M : ℕ}
    (hc : IsAdditionChain c) (hlast : c.getLast? = some M) (hM : 0 < M) :
    ∀ t : ℕ, ∃ c' : List ℕ, IsAdditionChain c' ∧ c'.getLast? = some (2 ^ t * M) ∧
      c'.length = c.length + t ∧ M ∈ c'
  | 0 => ⟨c, hc, by simpa using hlast, by simp, List.mem_of_getLast? hlast⟩
  | t + 1 => by
    obtain ⟨c', hc', hlast', hlen', hMmem⟩ := doubling_extension hc hlast hM t
    have hcur_mem : 2 ^ t * M ∈ c' := List.mem_of_getLast? hlast'
    have hcur_pos : 0 < 2 ^ t * M := Nat.mul_pos (pow_pos (by decide) t) hM
    have hnext_eq : 2 ^ t * M + 2 ^ t * M = 2 ^ (t + 1) * M := by rw [pow_succ]; ring
    have hc'' : IsAdditionChain (c' ++ [2 ^ t * M + 2 ^ t * M]) :=
      append_sum_chain hc' hlast' hcur_mem hcur_mem (by omega)
    refine ⟨c' ++ [2 ^ t * M + 2 ^ t * M], hc'', ?_, ?_, List.mem_append_left _ hMmem⟩
    · simp [hnext_eq]
    · simp [hlen']; omega

private theorem additionChainLength_two_pow_sub_one_two_mul {m : ℕ} (hm : 0 < m) :
    additionChainLength (2 ^ (2 * m) - 1) ≤ additionChainLength (2 ^ m - 1) + m + 1 := by
  set M := 2 ^ m - 1
  have h2m_ge : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  have hM_pos : 0 < M := by omega
  obtain ⟨c, hc, hlast, hlen⟩ := exists_optimal_chain hM_pos
  obtain ⟨c', hc', hlast', hlen', hMmem⟩ := doubling_extension hc hlast hM_pos m
  have hcur_mem : 2 ^ m * M ∈ c' := List.mem_of_getLast? hlast'
  have hc'' : IsAdditionChain (c' ++ [2 ^ m * M + M]) :=
    append_sum_chain hc' hlast' hcur_mem hMmem (by omega)
  have htarget : 2 ^ m * M + M = 2 ^ (2 * m) - 1 := by
    have h2m_sq : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
    zify [h2m_sq]
    have hMz : (M : ℤ) = (2 : ℤ) ^ m - 1 := by
      change ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - 1
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ m)]
      push_cast
      rfl
    rw [hMz, two_mul, pow_add]
    ring
  refine additionChainLength_le (c' ++ [2 ^ m * M + M]) hc'' ?_ ?_
  · simp [htarget]
  · simp [hlen', hlen]; omega

private theorem star_chain_two_mul {m : ℕ} (hm : 0 < m)
    (hopt : additionChainLength (2 * m) = additionChainLength m + 1)
    (hstar : ∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some m ∧
      cs.length = additionChainLength m + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) :
    ∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some (2 * m) ∧
      cs.length = additionChainLength (2 * m) + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j := by
  obtain ⟨cs, hcs, hlast, hlen, hstep⟩ := hstar
  have hmem : m ∈ cs := List.mem_of_getLast? hlast
  have hcs' : IsAdditionChain (cs ++ [m + m]) :=
    append_sum_chain hcs hlast hmem hmem (by omega)
  refine ⟨cs ++ [m + m], hcs', by simp [two_mul], by simp [hlen, hopt], ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i + 1 < cs.length
  · obtain ⟨j, hj, heq⟩ := hstep i hil
    refine ⟨j, List.mem_append_left _ hj, ?_⟩
    rw [List.getElem_append_left hil, List.getElem_append_left (by omega : i < cs.length)]
    exact heq
  · have hi_eq : i + 1 = cs.length := by omega
    have hi_lt : i < cs.length := by omega
    have hcs_ne : cs ≠ [] := by intro h; rw [h] at hlast; simp at hlast
    have hcsi : cs[i] = m := by
      have hlast_eq : cs[cs.length - 1]'(by omega) = m := by
        rw [List.getLast?_eq_some_iff] at hlast
        obtain ⟨xs, hxs⟩ := hlast
        simp [hxs]
      simpa [show cs.length - 1 = i by omega] using hlast_eq
    refine ⟨m, List.mem_append_left _ hmem, ?_⟩
    rw [List.getElem_append_right (by omega : cs.length ≤ i + 1)]
    rw [List.getElem_append_left hi_lt, hcsi]
    simp [show i + 1 - cs.length = 0 by omega]

/-- Scholz conjecture for odd integers `n` admitting no optimal star addition chain. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some n ∧
      cs.length = additionChainLength n + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

/-- Scholz conjecture for doubling-drop even integers `n = 2 * m` (`ℓ(2m) ≤ ℓ(m)`) admitting no
optimal star addition chain. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → additionChainLength (2 * m) ≤ additionChainLength m →
    ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some (2 * m) ∧
      cs.length = additionChainLength (2 * m) + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
    additionChainLength (2 ^ (2 * m) - 1) ≤ 2 * m - 1 + additionChainLength (2 * m)

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1.H2 := by
  intro hodd_case hdrop_case n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hnostar
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, rfl⟩ := heven
      have hm : 0 < m := by omega
      have h2m : m + m = 2 * m := by ring
      rw [h2m] at hnostar ⊢
      have hle := additionChainLength_two_mul_le hm
      by_cases hdrop : additionChainLength (2 * m) ≤ additionChainLength m
      · exact hdrop_case m hm hdrop hnostar
      · have hopt : additionChainLength (2 * m) = additionChainLength m + 1 := by omega
        have hnostar_m : ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some m ∧
            cs.length = additionChainLength m + 1 ∧
            ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) :=
          fun hsm => hnostar (star_chain_two_mul hm hopt hsm)
        have hih := ih m (by omega) hm hnostar_m
        have hstep := additionChainLength_two_pow_sub_one_two_mul hm
        omega
    · exact hodd_case n hn hodd hnostar

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1
