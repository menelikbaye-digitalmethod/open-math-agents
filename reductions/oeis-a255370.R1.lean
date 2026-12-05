import OMAStatements.S_oeis_a255370

/-!
# Prime divisors in the coprime spiral

For a prime p above the nine reserved entries, replace a proposed value m by the product
of p and the distinct prime divisors of m smaller than p. Until a prime divisor at least
p appears, this preserves all coprimality constraints and creates no strict connection.
If m contains a larger prime, the replacement is strictly smaller. Consequently new prime
divisors above the seeds enter in increasing order. Even with arbitrarily large prime powers,
the greedy rule bounds the next value by the primorial of p until p first occurs as a divisor.

Separately, an admissible power of p has exactly the same placement constraints as p.
This reduces appearance of every prime as a term to unboundedness and production of a
pure power for each prime already present as a divisor.
-/

-- Credit: @DanielZagaynov

namespace CoprimeSpiral
open OMA.S_oeis_a255370

private def small (m p : ℕ) := m.primeFactors.filter (· < p)
private def rep (m p : ℕ) := ∏ r ∈ insert p (small m p), r

private theorem rep_support {m p : ℕ} (hp : p.Prime) :
    (rep m p).primeFactors = insert p (small m p) := by
  apply Nat.primeFactors_prod
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact hp
  · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1

private theorem rep_gt_one {m p : ℕ} (hp : p.Prime) : 1 < rep m p := by
  have h : p ∈ (rep m p).primeFactors := by rw [rep_support hp]; simp
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp h).2.2)
    (Nat.dvd_of_mem_primeFactors h))

private theorem small_mem {m p r : ℕ} (hr : r < p) (hp : p.Prime) :
    r ∈ (rep m p).primeFactors ↔ r ∈ m.primeFactors := by
  simp [rep_support hp, small, hr, hr.ne]

private theorem rep_coprime {m p v : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hv : ∀ r ∈ v.primeFactors, r < p) :
    (rep m p).Coprime v ↔ m.Coprime v := by
  have hc := rep_gt_one (m := m) hp
  by_cases hz : v = 0
  · subst v
    simp only [Nat.coprime_zero_right]
    omega
  rw [← Nat.disjoint_primeFactors (by omega) hz, ← Nat.disjoint_primeFactors (by omega) hz,
    Finset.disjoint_left, Finset.disjoint_left]
  exact ⟨fun h r hr hv' => h ((small_mem (hv r hv') hp).2 hr) hv',
    fun h r hr hv' => h ((small_mem (hv r hv') hp).1 hr) hv'⟩

private theorem rep_strict {m p v : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hv : ∀ r ∈ v.primeFactors, r < p) :
    StrictConn (rep m p) v → StrictConn m v := by
  rintro ⟨_,hv1,h|h⟩
  · have hmem : p ∈ (rep m p).primeFactors := by simp [rep_support hp]
    exact (lt_irrefl p (hv p (h hmem))).elim
  · exact ⟨hm,hv1,Or.inr (fun r hr => (small_mem (hv r hr) hp).1 (h hr))⟩

private theorem rep_ok {L : List ℕ} {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hv : ∀ j r, r ∈ (val L j).primeFactors → r < p) (hok : Ok L m) :
    Ok L (rep m p) := by
  intro j hj hj'
  obtain ⟨h1,h2,h3⟩ := hok j hj hj'
  exact ⟨fun h => (rep_coprime hm hp (hv j)).2 (h1 h),
    fun h hc => h2 h ((rep_coprime hm hp (hv j)).1 hc),
    fun h hs => h3 h (rep_strict hm hp (hv j) hs)⟩

private theorem prod_mono {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ r ∈ t, 0 < r) :
    (∏ r ∈ s, r) ≤ ∏ r ∈ t, r := by
  exact Finset.prod_le_prod_of_subset_of_one_le hst (fun _ _ => Nat.zero_le _) (fun r hr _ => ht r hr)

private theorem rep_lt_of_factor {p m q : ℕ} (hpq : p < q) (hq : q ∈ m.primeFactors)
    (hm : 0 < m) : rep m p < m := by
  have hsmall : ∀ r ∈ small m p, r < p := fun r h => (Finset.mem_filter.mp h).2
  have hpos : 0 < ∏ r ∈ small m p, r :=
    Finset.prod_pos (fun r h => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos)
  have hq' : q ∉ small m p := fun h => (not_lt_of_ge hpq.le) (hsmall q h)
  have hp' : p ∉ small m p := fun h => lt_irrefl p (hsmall p h)
  have hsub : insert q (small m p) ⊆ m.primeFactors :=
    Finset.insert_subset hq (Finset.filter_subset _ _)
  calc
    rep m p = p * ∏ r ∈ small m p, r := Finset.prod_insert hp'
    _ < q * ∏ r ∈ small m p, r := Nat.mul_lt_mul_of_pos_right hpq hpos
    _ = ∏ r ∈ insert q (small m p), r := by rw [Finset.prod_insert hq']
    _ ≤ ∏ r ∈ m.primeFactors, r := prod_mono hsub (fun r h => (Nat.prime_of_mem_primeFactors h).pos)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)

private theorem tab_len (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem term (n : ℕ) : a (n + 1) = next (tab n) := by
  simp [a, tab, List.getD_eq_getElem?_getD, tab_len]

private theorem seed_bound (j : ℕ) : initVal j ≤ 9 := by
  unfold initVal
  split_ifs <;> decide

private theorem seed_factors {p : ℕ} (h : 9 < p) (j r : ℕ) (hr : r ∈ (initVal j).primeFactors) :
    r < p := by
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2)
    (Nat.dvd_of_mem_primeFactors hr)).trans_lt ((seed_bound _).trans_lt h)

private theorem occurs_at_seed (j : ℕ) (hj : initVal j ≠ 0) : a (j + 1) = initVal j := by
  rw [term, next, tab_len, if_pos hj]

private theorem small_prime_occurs {p : ℕ} (hp : p.Prime) (hs : p≤9) :
    ∃ k, 1≤k ∧ a k=p := by
  have seed (j : ℕ) (hj : initVal j=p) : ∃ k, 1≤k ∧ a k=p := by
    refine ⟨j+1,by omega,?_⟩
    exact (occurs_at_seed j (hj ▸ hp.ne_zero)).trans hj
  interval_cases p <;> first
    | solve | norm_num at hp
    | exact seed 1 rfl
    | exact seed 10 rfl
    | exact seed 14 rfl
    | exact seed 18 rfl

private theorem seed_occurs {p : ℕ} (hp : p.Prime) (h : p ≤ 9) :
    ∃ n, 1 ≤ n ∧ p ∈ (a n).primeFactors := by
  obtain ⟨n,hn,hv⟩ := small_prime_occurs hp h
  exact ⟨n,hn,by simp [hv,hp.primeFactors]⟩

private def primeProduct (p : ℕ) := ∏ r ∈ (Finset.Icc 1 p).filter Nat.Prime, r

private theorem rep_le_bound (m p : ℕ) (hp : p.Prime) :
    rep m p ≤ primeProduct p := by
  apply prod_mono
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, le_rfl⟩,hp⟩
    · obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hr
      have hprime := Nat.prime_of_mem_primeFactors hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hlt.le⟩, hprime⟩
  · exact fun r h => (Finset.mem_filter.mp h).2.pos

private theorem next_le_rep (L : List ℕ) {p : ℕ} (hp : p.Prime) (h9 : 9 < p)
    (hL : ∀ x ∈ L, ∀ r ∈ x.primeFactors, r < p) (hh : initVal L.length = 0)
    (hm : 1 < next L) : next L ≤ rep (next L) p := by
  let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j, initVal j ≠ m) ∧ Ok L m}
  have heq : next L = sInf S := by simp [S, next, hh]
  have hne : S.Nonempty := by
    by_contra! hn
    rw [hn, Nat.sInf_empty] at heq
    omega
  have hmem : next L ∈ S := heq ▸ Nat.sInf_mem hne
  have hval (j r : ℕ) (hr : r ∈ (val L j).primeFactors) : r < p := by
    unfold val at hr
    split at hr
    next hj =>
      rw [List.getD_eq_getElem L 0 hj] at hr
      exact hL _ (List.getElem_mem hj) _ hr
    next => exact seed_factors h9 _ _ hr
  have hp' : p ∈ (rep (next L) p).primeFactors := by simp [rep_support hp]
  have hrep : rep (next L) p ∈ S := by
    refine ⟨by have := rep_gt_one (m := next L) hp; omega, ?_, ?_,
      rep_ok hm hp hval hmem.2.2.2⟩
    · exact fun h => lt_irrefl p (hL _ h _ hp')
    · intro j he
      rw [← he] at hp'
      exact lt_irrefl p (seed_factors h9 _ _ hp')
  exact heq.le.trans (Nat.sInf_le hrep)

private theorem bounded_factors {p : ℕ} (hp : p.Prime) (h9 : 9 < p) (n : ℕ)
    (hmiss : ∀ k, 1 ≤ k → k ≤ n → p ∉ (a k).primeFactors) :
    ∀ x ∈ tab n, ∀ r ∈ x.primeFactors, r < p := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    have hprev := ih (fun k hk hk' => hmiss k hk (by omega))
    intro x hx q hq
    rw [tab, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hprev _ h _ hq
    by_cases hs : initVal (tab n).length = 0
    · have hm : 1 < next (tab n) :=
        (Nat.prime_of_mem_primeFactors hq).one_lt.trans_le
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
            (Nat.dvd_of_mem_primeFactors hq))
      have hne : q ≠ p := by
        rintro rfl
        apply hmiss (n+1) (by omega) le_rfl
        rwa [term]
      by_contra! hle
      have hlt := rep_lt_of_factor (lt_of_le_of_ne hle (Ne.symm hne)) hq (by omega)
      exact (not_lt_of_ge (next_le_rep _ hp h9 hprev hs hm)) hlt
    · have heq : next (tab n) = initVal (tab n).length := by rw [next, if_pos hs]
      rw [heq] at hq
      exact seed_factors h9 _ _ hq

/-- Every prime above the reserved seeds enters the spiral before every larger prime divisor. -/
theorem earlier_prime_divisor {p q n : ℕ} (hp : p.Prime) (h9 : 9 < p) (hpq : p < q)
    (hn : 1 ≤ n) (hq : q ∈ (a n).primeFactors) :
    ∃ k, 1 ≤ k ∧ k < n ∧ p ∈ (a k).primeFactors := by
  by_contra! hmiss
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [term] at hq
  by_cases hs : initVal (tab k).length = 0
  · have hm := (Nat.prime_of_mem_primeFactors hq).one_lt.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
        (Nat.dvd_of_mem_primeFactors hq))
    have hl := bounded_factors hp h9 k (fun j hj hj' => hmiss j hj (by omega))
    exact (not_lt_of_ge (next_le_rep _ hp h9 hl hs hm)) (rep_lt_of_factor hpq hq (by omega))
  · rw [next, if_pos hs] at hq
    exact (not_lt_of_ge hpq.le) (seed_factors h9 _ _ hq)

/-- An entry exceeding the primorial of a prime above the seeds forces that prime to have
already divided an earlier entry. Neither assertion assumes that the spiral continues forever. -/
theorem earlier_of_large {p n : ℕ} (hp : p.Prime) (h9 : 9 < p) (hn : 1 ≤ n)
    (hB : max 9 (∏ r ∈ (Finset.Icc 1 p).filter Nat.Prime, r) < a n) :
    ∃ k, 1 ≤ k ∧ k < n ∧ p ∈ (a k).primeFactors := by
  by_contra! hmiss
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [term] at hB
  have hlarge := (le_max_left 9 _).trans_lt hB
  have hb := (le_max_right 9 _).trans_lt hB
  by_cases hs : initVal (tab k).length = 0
  · have hl := bounded_factors hp h9 k (fun j hj hj' => hmiss j hj (by omega))
    have hrep := next_le_rep (tab k) hp h9 hl hs (by omega)
    exact (not_le_of_gt hb) (hrep.trans (rep_le_bound _ _ hp))
  · rw [next, if_pos hs] at hlarge
    exact (not_lt_of_ge (seed_bound _)) hlarge

/-- If the spiral entries are unbounded, every prime divides at least one positive entry. -/
theorem occurs_as_factor
    (hu : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n) {p : ℕ} (hp : p.Prime) :
    ∃ n, 1 ≤ n ∧ p ∈ (a n).primeFactors := by
  by_cases h : p ≤ 9
  · exact seed_occurs hp h
  obtain ⟨n,hn,hB⟩ := hu (max 9 (primeProduct p))
  obtain ⟨j,hj,_,hr⟩ := earlier_of_large hp (by omega) hn hB
  exact ⟨j,hj,hr⟩

private theorem mem_tab_occurs {p : ℕ} (n : ℕ) (h : p∈tab n) :
    ∃ k, 1≤k ∧ a k=p := by
  induction n with
  | zero => simp [tab] at h
  | succ n ih =>
    rw [tab,List.mem_append,List.mem_singleton] at h
    rcases h with h|h
    · exact ih h
    · exact ⟨n+1,by omega,(term n).trans h.symm⟩

private theorem ok_of_power {L : List ℕ} {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (h : Ok L (p^e)) : Ok L p := by
  have hp1 : 1<p^e := Nat.one_lt_pow he.ne' hp.one_lt
  intro j hj occupied
  obtain ⟨near,far,knight⟩ := h j hj occupied
  have hc := Nat.coprime_pow_left_iff he p (val L j)
  refine ⟨fun cond => hc.mp (near cond),fun cond ok => far cond (hc.mpr ok),?_⟩
  intro cond hconn
  apply knight cond
  simpa only [StrictConn,Nat.primeFactors_pow p he.ne',hp1,hp.one_lt,true_and] using hconn

/-- Every positive power of a prime appearing at a positive position forces
the base prime itself to occur at a positive position. -/
theorem power_descent (p e n : ℕ) (hp : p.Prime) (he : 0<e) (hn : 1≤n) (occ : a n=p^e) :
    ∃ k : ℕ, 1≤k ∧ a k=p := by
  by_cases hsmall : p≤9
  · exact small_prime_occurs hp hsmall
  cases n with
  | zero => omega
  | succ n =>
    let L := tab n
    have hterm : next L=p^e := (term n).symm.trans occ
    have hle : p≤p^e := by simpa using (Nat.pow_le_pow_right hp.pos (show 1≤e from he))
    have hh : initVal L.length=0 := by
      by_contra h
      have hnseed := seed_bound L.length
      rw [next,if_pos h] at hterm
      omega
    by_cases hin : p∈L
    · exact mem_tab_occurs n hin
    let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j, initVal j ≠ m) ∧ Ok L m}
    have hs : sInf S=p^e := by simpa [next,hh,S] using hterm
    have hne : S.Nonempty := by
      by_contra! h
      rw [h,Nat.sInf_empty] at hs
      omega
    have hm : p^e∈S := hs ▸ Nat.sInf_mem hne
    have hprime : p∈S := ⟨hp.pos,hin,fun j h => hsmall (h ▸ seed_bound j),
      ok_of_power hp he hm.2.2.2⟩
    have hreverse : p^e≤p := hs ▸ Nat.sInf_le hprime
    exact ⟨n+1,by omega,occ.trans (by omega)⟩

end CoprimeSpiral

namespace OMA.R_oeis_a255370_R1
open OMA.S_oeis_a255370

def H1 : Prop := ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n

def H2 : Prop := ∀ p : ℕ, p.Prime → (∃ j, 1 ≤ j ∧ p ∈ (a j).primeFactors) →
    ∃ n e : ℕ, 1 ≤ n ∧ 0 < e ∧ a n = p ^ e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255370.main := by
  intro h1 h2 p hp
  obtain ⟨n,e,hn,he,hpow⟩ := h2 p hp (CoprimeSpiral.occurs_as_factor h1 hp)
  exact CoprimeSpiral.power_descent p e n hp he hn hpow

end OMA.R_oeis_a255370_R1
