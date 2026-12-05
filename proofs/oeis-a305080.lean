import OMAStatements.S_oeis_a305080

-- Credit: @asherlanzone

open Finset

namespace A305080Proof

private def seed : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31}

set_option maxRecDepth 8000 in
private theorem primeSum (n : ℕ) (hn : 31 ≤ n) :
    ∃ s : Finset ℕ, s.sum id = n ∧
      ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ p ≤ max 31 (n - 31) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 93
    · have cover : Icc 31 93 ⊆ seed.powerset.image (fun s => s.sum id) := by decide
      obtain ⟨s, hs, heq⟩ := mem_image.mp (cover (mem_Icc.mpr ⟨hn, hsmall⟩))
      have hp : ∀ p ∈ seed, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ 31 := by decide
      refine ⟨s, heq, fun p hmem => ?_⟩
      obtain ⟨hprime, hlo, hhi⟩ := hp p (mem_powerset.mp hs hmem)
      exact ⟨hprime, hlo, le_trans hhi (le_max_left ..)⟩
    · obtain ⟨p, hp, hlo, hhi⟩ :=
        Nat.exists_prime_lt_and_le_two_mul ((n - 31) / 2) (by omega)
      obtain ⟨s, hsum, hparts⟩ := ih (n - p) (by omega) (by omega)
      have hfresh : p ∉ s := fun h => by have := (hparts p h).2.2; omega
      refine ⟨insert p s, by rw [sum_insert hfresh, hsum]; change p + (n-p) = n; omega, ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp, by omega, by omega⟩
      · obtain ⟨hq', hl, hu⟩ := hparts q hq
        exact ⟨hq', hl, by omega⟩

private def partitions (n : ℕ) : Set (Finset ℕ) :=
  {s | s.sum id = n ∧ (∀ p ∈ s, Squarefree p) ∧
    (∀ p ∈ s, ∀ q ∈ s, p ∣ q → p = q) ∧
    ((SimpleGraph.fromRel (fun x y : ℕ => 1 < Nat.gcd x y)).induce (s : Set ℕ)).Connected}

private theorem profile {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) ∧ (p * q).primeFactorsList.length = 2 := by
  refine ⟨Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes hp hq).mpr hne, hp.prime.squarefree, hq.prime.squarefree⟩, ?_⟩
  simpa [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] using
    (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq

private theorem valid {s : Finset ℕ} (h6 : 6 ∈ s)
    (h : ∀ x ∈ s, Squarefree x ∧ x.primeFactorsList.length = 2 ∧ (2 ∣ x ∨ 3 ∣ x)) :
    s ∈ partitions (s.sum id) := by
  refine ⟨rfl, fun x hx => (h x hx).1, ?_, ?_⟩
  · intro p hp q hq hd
    have pn := (h p hp).1.ne_zero
    have qn := (h q hq).1.ne_zero
    have eq := (Nat.primeFactorsList_sublist_of_dvd hd qn).eq_of_length_le
      (by rw [(h p hp).2.1, (h q hq).2.1])
    simpa [Nat.prod_primeFactorsList pn, Nat.prod_primeFactorsList qn] using
      congrArg List.prod eq
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨6, h6⟩, ?_⟩
    intro v
    by_cases he : 6 = v.val
    · have h' : (⟨6,h6⟩ : (s : Set ℕ)) = v := Subtype.ext he
      rw [h']
    · apply SimpleGraph.Adj.reachable
      change 6 ≠ v.val ∧ (1 < Nat.gcd 6 v.val ∨ 1 < Nat.gcd v.val 6)
      refine ⟨he, Or.inl ?_⟩
      rcases (h v.val v.property).2.2 with h2 | h3
      · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v.val (by decide : 0 < 6))
          (Nat.dvd_gcd (by decide : 2 ∣ 6) h2)
        omega
      · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v.val (by decide : 0 < 6))
          (Nat.dvd_gcd (by decide : 3 ∣ 6) h3)
        omega

private theorem marked {n q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 3*q+84 ≤ n) :
    ∃ s ∈ partitions n, 3*q ∈ s ∧
      ∀ r : ℕ, r.Prime → 7 ≤ r → 3*r ∈ s → r = q := by
  classical
  let t : Finset ℕ := if n % 2 = 0 then {5,q} else {q}
  have tq : q ∈ t := by by_cases h : n % 2 = 0 <;> simp [t,h]
  have tmem : ∀ r ∈ t, r = 5 ∨ r = q := by
    intro r hr
    by_cases h : n % 2 = 0
    · simpa [t,h] using hr
    · exact Or.inr (by simpa [t,h] using hr)
  have tprime : ∀ r ∈ t, r.Prime ∧ 5 ≤ r := by
    intro r hr
    rcases tmem r hr with rfl | rfl
    · decide
    · exact ⟨hq, by omega⟩
  have hodd := hq.eq_two_or_odd.resolve_left (by omega)
  have tsum : t.sum id = if n % 2 = 0 then 5+q else q := by
    by_cases hn2 : n % 2 = 0 <;> simp [t, hn2, show 5 ≠ q by omega]
  let m := (n - 6 - 3*t.sum id)/2
  have hm : 31 ≤ m ∧ 6 + 2*m + 3*t.sum id = n := by
    dsimp [m]
    rw [tsum]
    split <;> omega
  obtain ⟨u, hu, hparts⟩ := primeSum m hm.1
  let e := insert 3 u
  have emem : ∀ p ∈ e, p.Prime ∧ 3 ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · decide
    · exact ⟨(hparts p hp).1, by have := (hparts p hp).2.1; omega⟩
  let s := e.image (2 * ·) ∪ t.image (3 * ·)
  have smem (v : ℕ) : v ∈ s ↔ (∃ p ∈ e, 2*p = v) ∨ (∃ r ∈ t, 3*r = v) := by
    simp [s]
  have distinct {p r : ℕ} (hr : r ∈ t) : 2*p ≠ 3*r := by
    have ⟨hrp, hr5⟩ := tprime r hr
    have := hrp.eq_two_or_odd.resolve_left (by omega)
    omega
  have disj : Disjoint (e.image (2 * ·)) (t.image (3 * ·)) := by
    apply disjoint_left.mpr
    rintro _ hv hw
    obtain ⟨p, _, rfl⟩ := mem_image.mp hv
    obtain ⟨r, hr, he⟩ := mem_image.mp hw
    exact distinct hr he.symm
  have ssum : s.sum id = n := by
    rw [show s = _ from rfl, sum_union disj, sum_image (by intro x _ y _ h; dsimp at h; omega),
      sum_image (by intro x _ y _ h; dsimp at h; omega)]
    change (∑ p ∈ e, 2*p) + (∑ r ∈ t, 3*r) = n
    have he : e.sum id = 3 + m := by
      rw [show e = insert 3 u from rfl, sum_insert (by intro h; have := (hparts 3 h).2.1; omega), hu]
      rfl
    calc
      _ = 2 * e.sum id + 3 * t.sum id :=
        congrArg₂ (· + ·) (Finset.mul_sum e id 2).symm (Finset.mul_sum t id 3).symm
      _ = n := by rw [he]; omega
  refine ⟨s, ?_, (smem _).mpr (Or.inr ⟨q, tq, rfl⟩), ?_⟩
  · rw [← ssum]
    apply valid ((smem 6).mpr (Or.inl ⟨3, mem_insert_self .., rfl⟩))
    intro v hv
    rcases (smem v).mp hv with ⟨p,hp,rfl⟩ | ⟨r,hr,rfl⟩
    · obtain ⟨hprime,hlo⟩ := emem p hp
      have h := profile Nat.prime_two hprime (by omega)
      exact ⟨h.1, h.2, Or.inl (dvd_mul_right ..)⟩
    · obtain ⟨hprime,hlo⟩ := tprime r hr
      have h := profile Nat.prime_three hprime (by omega)
      exact ⟨h.1, h.2, Or.inr (dvd_mul_right ..)⟩
  · intro r hr hr7 hmem
    rcases (smem _).mp hmem with ⟨p,_,he⟩ | ⟨r',hr',he⟩
    · have := hr.eq_two_or_odd.resolve_left (by omega)
      omega
    · have := tmem r' hr'
      omega

private theorem partitionsFinite (n : ℕ) : (partitions n).Finite := by
  apply ((range (n+1)).powerset.finite_toSet).subset
  intro s hs
  apply mem_powerset.mpr
  intro x hx
  have hsum := (show s.sum id = n from hs.1)
  have bound := single_le_sum (f := id) (fun (i : ℕ) _ => Nat.zero_le (id i)) hx
  exact mem_range.mpr (by change x ≤ s.sum id at bound; omega)

end A305080Proof

open A305080Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a305080.main := by
  classical
  intro k
  let q (i : ℕ) := Nat.nth Nat.Prime (i+7)
  have mono : StrictMono q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp
    (show StrictMono (fun i : ℕ => i+7) by intro i j hij; dsimp; omega)
  have qlo (i : ℕ) : 7 ≤ q i := le_trans (show 7 ≤ i+7 by omega)
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (i+7))
  refine ⟨3*q k + 84, ?_⟩
  intro n hn
  have ex (i : Fin (k+1)) := marked (n := n) (q := q i) (Nat.prime_nth_prime _)
    (qlo i)
    (by have := mono.monotone (show i.val ≤ k by omega); omega)
  choose f hf hm hu using ex
  have inj : Function.Injective f := by
    intro i j h
    have mem := hm i
    rw [h] at mem
    have eq := hu j (q i) (Nat.prime_nth_prime _) (qlo i) mem
    exact Fin.ext (mono.injective eq)
  have bound := Set.ncard_le_ncard (show Set.range f ⊆ partitions n by
    rintro _ ⟨i,rfl⟩; exact hf i) (partitionsFinite n)
  rw [Set.ncard_range_of_injective inj, Nat.card_fin] at bound
  exact bound
