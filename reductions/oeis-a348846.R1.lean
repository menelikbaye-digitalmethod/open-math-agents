import OMAStatements.S_oeis_a348846
/-! Above p², only the ordinary greedy rule with tag p can target a
position having largest prime factor p. The exact rank condition below replaces
the original sInf, handles both parity classes, and gives two independent
coverage questions. The first-hit criterion deals also with repeated reductions.
Credit: @baenregod. -/
open OMA.S_oeis_a348846 Set
namespace OMA.DeVlieger
theorem sInf_hit (S : Set ℕ) {n : ℕ} (hn : 0 < n) (h : sInf S = n) : n ∈ S := by
  by_cases ne : S.Nonempty
  · rw [← h]; exact Nat.sInf_mem ne
  · rw [Set.not_nonempty_iff_eq_empty.mp ne] at h
    simp at h; omega

theorem odd_hit {table : ℕ → Option ℕ} {i k n : ℕ} (odd : Odd n) (hn : 1 < n)
    (h : chosenIndex table i k = n) :
    k < n ∧ greatestPrimeFactor k ∣ n ∧ greatestPrimeFactor n ≤ greatestPrimeFactor k ∧ table n = none := by
  classical
  unfold chosenIndex at h
  split at h
  · obtain ⟨j,hj⟩ := odd; omega
  · split at h
    · obtain ⟨_,⟨e,he⟩,_⟩ := sInf_hit _ (by omega) h
      cases e with
      | zero => simp_all
      | succ e => rw [pow_succ] at he; obtain ⟨j,hj⟩ := odd; omega
    · exact sInf_hit _ (by omega) h

theorem gpf_le (k : ℕ) : greatestPrimeFactor k ≤ max 1 k := by
  apply max_le (le_max_left ..)
  exact Finset.sup_le fun p hp => (Nat.le_of_mem_primeFactors hp).trans (le_max_right ..)

theorem odd_prime_untouched {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (table : ℕ → Option ℕ) (i k : ℕ) : chosenIndex table i k ≠ p := by
  intro h
  have ch := odd_hit ho hp.one_lt h
  have eq : greatestPrimeFactor p = p := by simp [greatestPrimeFactor,hp.primeFactors,hp.one_le]
  have bound := gpf_le k
  rw [eq] at ch
  have := hp.one_lt
  omega

theorem prime_entry {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∀ j ≤ p, before j p = none := by
  intro j
  induction j with
  | zero => simp [before]
  | succ i ih =>
    intro hij
    have prev := ih (by omega)
    simp only [before]
    split
    · simp [process,Function.update_of_ne (Ne.symm (odd_prime_untouched hp ho _ _ _)),
        Function.update_of_ne (by omega : p ≠ i),prev]
    · exact prev

theorem prime_fixed {p : ℕ} (hp : p.Prime) (ho : Odd p) : p ∈ fixedPoints p := by
  exact ⟨by simp [a,value,prime_entry hp ho p le_rfl],by simp [greatestPrimeFactor,hp.primeFactors,hp.one_le]⟩

/-- Once recorded or reduced, an odd column carries the same stored value forever. -/
theorem odd_persists {n i : ℕ} (ho : Odd n) (hn : 1<n) (table : ℕ → Option ℕ)
    {v : ℕ} (hv : table n = some v) : process table i n = some v := by
  classical
  let recd := Function.update table i (some (value table i))
  have fixed : recd n = some v := by
    by_cases e : n=i
    · subst i; simp [recd,value,hv]
    · simp [recd,e,hv]
  have miss : chosenIndex recd i (value table i) ≠ n := by
    intro hit
    have := (odd_hit ho hn hit).2.2.2
    simp_all
  change Function.update recd _ _ n = some v
  rwa [Function.update_of_ne miss.symm]

theorem odd_values {n : ℕ} (ho : Odd n) (hn : 1<n) (j : ℕ) :
    before j n = none ∨ before j n = some n ∨ before j n = some (n / greatestPrimeFactor n) := by
  induction j with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [before]
    split
    · rcases ih with prev|prev|prev
      · classical
        let t := before i
        let recd := Function.update t i (some (value t i))
        let m := chosenIndex recd i (value t i)
        have step : process t i n = Function.update recd m (some (value recd m / greatestPrimeFactor (value recd m))) n := rfl
        rw [step]
        by_cases hit : m = n
        · right;right
          have no := (odd_hit ho hn (show chosenIndex recd i (value t i) = n from hit)).2.2.2
          rw [hit,Function.update_self]
          simp [value,no]
        · rw [Function.update_of_ne (Ne.symm hit)]
          by_cases e : n=i
          · subst i
            right;left
            simp [recd,t,value,prev]
          · left; simp [recd,t,e,prev]
      · exact Or.inr (Or.inl (odd_persists ho hn _ prev))
      · exact Or.inr (Or.inr (odd_persists ho hn _ prev))
    · exact ih
/-- Before an index is read, a first hit strictly reduces its original value,
and all subsequent divisions preserve that strict inequality. -/
theorem before_small {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n) :
    before j n = none ∨ ∃ v < n, before j n = some v := by
  induction j with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have ne : n ≠ i := by omega
    have prev := ih (by omega)
    rw [before]
    split
    · let t := before i
      let recd := Function.update t i (some (value t i))
      let m := chosenIndex recd i (value t i)
      have rr : recd n = before i n := Function.update_of_ne ne ..
      have step : process t i n = Function.update recd m (some (value recd m / greatestPrimeFactor (value recd m))) n := rfl
      rw [step]
      by_cases hit : m = n
      · rw [hit,Function.update_self]
        right
        refine ⟨_,?_,rfl⟩
        rcases prev with h|⟨v,hv,hh⟩
        · have g : 1 < greatestPrimeFactor n := by
            apply lt_of_lt_of_le (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
            apply le_trans _ (le_max_right ..)
            exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr
              ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩)
          simpa [value,rr,h] using Nat.div_lt_self (by omega : 0<n) g
        · simpa [value,rr,hh] using (Nat.div_le_self v (greatestPrimeFactor v)).trans_lt hv
      · rwa [Function.update_of_ne (Ne.symm hit),rr]
    · exact prev

theorem before_none_iff (n j : ℕ) (hj : j ≤ n) :
    before j n = none ↔ ∀ i < j, 2 ≤ i →
      chosenIndex (Function.update (before i) i (some (value (before i) i))) i (value (before i) i) ≠ n := by
  induction j with
  | zero => simp [before]
  | succ i ih =>
    have ne : n ≠ i := by omega
    have prev := ih (by omega)
    let t := before i
    let recd := Function.update t i (some (value t i))
    let m := chosenIndex recd i (value t i)
    have rr : recd n = before i n := Function.update_of_ne ne ..
    have now : before (i+1) n = none ↔ before i n = none ∧ (2 ≤ i → m ≠ n) := by
      rw [before]
      by_cases good : 2 ≤ i
      · rw [if_pos good]
        change Function.update recd m _ n = none ↔ _
        by_cases hit : m = n
        · rw [hit,Function.update_self]; simp [good]
        · rw [Function.update_of_ne (Ne.symm hit),rr]; simp [good,hit]
      · simp [good]
    rw [now,prev]
    constructor
    · rintro ⟨early,last⟩ q hq use
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with lt|rfl
      · exact early q lt use
      · exact last use
    · intro all
      exact ⟨fun q hq => all q (by omega),all i (by omega)⟩

theorem fixed_iff_never_targeted {n : ℕ} (hn : 2 ≤ n) :
    a n = n ↔ ∀ i < n, 2 ≤ i →
      chosenIndex (Function.update (before i) i (some (value (before i) i))) i (value (before i) i) ≠ n := by
  rw [← before_none_iff n n le_rfl]
  rcases before_small hn n le_rfl with h|⟨v,hv,h⟩
  · simp [a,value,h]
  · simp [a,value,h,hv.ne]

theorem gpf_cases (k : ℕ) : greatestPrimeFactor k = 1 ∨ (greatestPrimeFactor k).Prime := by
  classical
  by_cases ne : k.primeFactors.Nonempty
  · obtain ⟨v,hv,eq⟩ := Finset.sup_mem_of_nonempty (f := id) ne
    have pr := Nat.prime_of_mem_primeFactors hv
    change v = k.primeFactors.sup id at eq
    right; simpa [greatestPrimeFactor,← eq,pr.one_le] using pr
  · left; simp [greatestPrimeFactor,Finset.not_nonempty_iff_eq_empty.mp ne]

theorem prime_divisor_le {p n : ℕ} (hp : p.Prime) (d : p ∣ n) (hn : n ≠ 0) :
    p ≤ greatestPrimeFactor n :=
  (Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp,d,hn⟩)).trans (le_max_right ..)

theorem prime_stage_value {i : ℕ} (hi : i.Prime) : value (before i) i = i := by
  rcases hi.eq_two_or_odd' with rfl|h
  · decide +revert
  · exact (prime_fixed hi h).1

theorem tagged_hit {n p i : ℕ} (hp : p.Prime) (odd : Odd p)
    (tag : greatestPrimeFactor n = p) (large : p^2 < n) :
    let k := value (before i) i
    let t := Function.update (before i) i (some k)
    chosenIndex t i k = n ↔
      ¬i.Prime ∧ ¬(∃ e : ℕ, k=2^e) ∧ greatestPrimeFactor k = p ∧
      k < n ∧ p ∣ n ∧ t n = none ∧
      ∀ j : ℕ, k < j → j < n → p ∣ j → greatestPrimeFactor j ≤ p → t j ≠ none := by
  classical
  let k := value (before i) i
  let t := Function.update (before i) i (some k)
  let S (q : ℕ) := {m : ℕ | k < m ∧ q ∣ m ∧ greatestPrimeFactor m ≤ q ∧ t m = none}
  have hp2 := hp.two_le
  have npos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) large
  change chosenIndex t i k = n ↔ ¬i.Prime ∧ ¬(∃ e : ℕ, k=2^e) ∧ greatestPrimeFactor k = p ∧
      k < n ∧ p ∣ n ∧ t n = none ∧
      ∀ j : ℕ, k < j → j < n → p ∣ j → greatestPrimeFactor j ≤ p → t j ≠ none
  constructor
  · intro hit
    have ip : ¬ i.Prime := by
      intro h
      have val := prime_stage_value h
      have eq : 2*i = n := by simpa only [chosenIndex,if_pos h,k,val] using hit
      have div : i ∣ n := ⟨2,by omega⟩
      have b := prime_divisor_le h div npos.ne'
      rw [tag] at b
      nlinarith
    have kp : ¬ ∃ e : ℕ, k=2^e := by
      intro h
      have eq : sInf {m : ℕ | k < m ∧ (∃ e : ℕ, m = 2 ^ e) ∧ k < value t m} = n := by
        simpa only [chosenIndex,if_neg ip,if_pos h] using hit
      obtain ⟨_,⟨e,eqn⟩,_⟩ := sInf_hit _ npos eq
      have bound : greatestPrimeFactor n ≤ 2 := by
        apply max_le (by decide)
        apply Finset.sup_le
        intro v hv
        have pr := Nat.prime_of_mem_primeFactors hv
        have dvd := Nat.dvd_of_mem_primeFactors hv
        rw [eqn] at dvd
        exact Nat.le_of_dvd (by decide) (pr.dvd_of_dvd_pow dvd)
      rw [tag] at bound
      obtain ⟨j,hj⟩ := odd; omega
    have idx : sInf (S (greatestPrimeFactor k)) = n := by
      simpa only [chosenIndex,if_neg ip,if_neg kp] using hit
    obtain ⟨kn,d,b,no⟩ := sInf_hit _ npos idx
    have eq : greatestPrimeFactor k = p := by
      rw [tag] at b
      rcases gpf_cases k with o|pr
      · omega
      · exact le_antisymm (tag ▸ prime_divisor_le pr d npos.ne') b
    rw [eq] at idx d
    refine ⟨ip,kp,eq,kn,d,no,?_⟩
    intro j kj jn dj bj free
    have mem : j ∈ S p := ⟨kj,dj,bj,free⟩
    have le := Nat.sInf_le mem
    omega
  · rintro ⟨ip,kp,eq,kn,d,no,first⟩
    unfold chosenIndex
    simp only [if_neg ip,if_neg kp,eq]
    change sInf (S p) = n
    have mem : n ∈ S p := ⟨kn,d,tag.le,no⟩
    apply le_antisymm (Nat.sInf_le mem)
    have v := Nat.sInf_mem (⟨n,mem⟩ : (S p).Nonempty)
    by_contra! lt
    exact first _ v.1 lt v.2.1 v.2.2.1 v.2.2.2

end OMA.DeVlieger


namespace OMA.R_oeis_a348846_R1
open OMA.S_oeis_a348846 OMA.DeVlieger Set
/-- Every sufficiently high p-column is reached by a matching greedy stage. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ n : ℕ, greatestPrimeFactor n = p →
    p^3 < n → (∃ i < n, 2 ≤ i ∧
      let k := value (before i) i
      let t := Function.update (before i) i (some k)
      ¬i.Prime ∧ ¬(∃ e : ℕ, k=2^e) ∧ greatestPrimeFactor k = p ∧
      k < n ∧ p ∣ n ∧ t n = none ∧
      ∀ j : ℕ, k < j → j < n → p ∣ j → greatestPrimeFactor j ≤ p → t j ≠ none)
/-- At least one column in the middle interval escapes all matching stages. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∃ n : ℕ, p^2 < n ∧ n ≤ p^3 ∧
    greatestPrimeFactor n = p ∧ ¬(∃ i < n, 2 ≤ i ∧
      let k := value (before i) i
      let t := Function.update (before i) i (some k)
      ¬i.Prime ∧ ¬(∃ e : ℕ, k=2^e) ∧ greatestPrimeFactor k = p ∧
      k < n ∧ p ∣ n ∧ t n = none ∧
      ∀ j : ℕ, k < j → j < n → p ∣ j → greatestPrimeFactor j ≤ p → t j ≠ none)

theorem escape {n p : ℕ} (hp : p.Prime) (odd : Odd p)
    (tag : greatestPrimeFactor n = p) (large : p^2 < n) :
    a n = n ↔ ¬(∃ i < n, 2 ≤ i ∧
      let k := value (before i) i
      let t := Function.update (before i) i (some k)
      ¬i.Prime ∧ ¬(∃ e : ℕ, k=2^e) ∧ greatestPrimeFactor k = p ∧
      k < n ∧ p ∣ n ∧ t n = none ∧
      ∀ j : ℕ, k < j → j < n → p ∣ j → greatestPrimeFactor j ≤ p → t j ≠ none) := by
  have n2 : 2 ≤ n := by have := hp.two_le; nlinarith
  rw [fixed_iff_never_targeted n2]
  constructor
  · rintro never ⟨i,hin,hi,first⟩
    exact never i hin hi ((tagged_hit (i := i) hp odd tag large).mpr first)
  · intro no i hin hi hit
    exact no ⟨i,hin,hi,(tagged_hit (i := i) hp odd tag large).mp hit⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348846.main := by
  classical
  intro high mid p hp odd
  have bound {n : ℕ} (hn : n ∈ fixedPoints p) : n ≤ p^3 := by
    by_contra! greater
    have powle : p^2 ≤ p^3 := Nat.pow_le_pow_right hp.pos (by decide)
    exact ((escape hp odd hn.2 (powle.trans_lt greater)).mp hn.1) (high p hp odd n hn.2 greater)
  have finite : (fixedPoints p).Finite := (finite_Iic (p^3)).subset (fun _ hx => bound hx)
  obtain ⟨n,gt,_,tag,safe⟩ := mid p hp odd
  have mem : n ∈ fixedPoints p := ⟨(escape hp odd tag gt).mpr safe,tag⟩
  let F := finite.toFinset
  have nf : n ∈ F := finite.mem_toFinset.mpr mem
  have non : F.Nonempty := ⟨n,nf⟩
  have maxmem := finite.mem_toFinset.mp (F.max'_mem non)
  exact ⟨finite,F.max' non,⟨maxmem,fun x hx => F.le_max' _ (finite.mem_toFinset.mpr hx)⟩,
    gt.trans_le (F.le_max' _ nf),bound maxmem⟩
end OMA.R_oeis_a348846_R1
