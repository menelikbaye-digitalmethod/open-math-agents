import OMAStatements.S_oeis_a361197

/-!
# Counting solvable quadratic equations

OEIS A361197, by Luca Onnis, asks whether infinitely many n satisfy exactly
two of the equations k*x² + (k+1)*y² = n for 1 ≤ k ≤ n. The catalog
formalization is by @eltociear. Source: https://oeis.org/A361197 .

This proof shows that for every fixed t the integers satisfying at most t
equations have natural density zero. For each prime p ≡ 1 mod 4 choose
a representation x²+y²=p and mark the residue y² mod p. A sufficiently
large n hitting the mark supplies the index floor(n/p). Distinct primes
in any fixed group give distinct indices. The reciprocal prime sum in
each invertible residue class diverges: a right-sided von Mangoldt pole
bound and dominated convergence give this from Mathlib's L-series results.
The Chinese remainder theorem bounds the density of missed marks. Finitely
many disjoint groups suffice for any fixed number of hits.

For n ≥ 3 the minimum is characterized exactly by even squarefreeness
and avoidance of a finite collection of explicit congruences. Primorials
survive any fixed denominator cutoff at arbitrarily large indices. The
remaining quantitative question asks whether the cutoff ever reaches the
least survivor beyond each lower bound. This is equivalent to infinitude
of exact-two indices. No conclusion about their infinitude follows from
their sparsity alone.
-/

namespace QuadraticCounts
open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter
open scoped Topology

/-- The reciprocals of primes in any invertible residue class diverge.
Multiplying the von Mangoldt series by t at s = 1 + t isolates its pole.
Its prime terms are dominated by the corresponding prime reciprocals. -/
theorem reciprocal_divergence {q : ℕ} [NeZero q] (a : ZMod q) (unit : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then 1 / (n : ℝ) else 0) := by
  intro finite
  let F (t : ℝ) (n : ℕ) := t * (residueClass a n / (n : ℝ) ^ (1 + t))
  let B (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n : ℝ) +
    (if n.Prime ∧ (n : ZMod q) = a then 1 / (n : ℝ) else 0)
  have sumB : Summable B := (summable_residueClass_non_primes_div a).add finite
  have point (n : ℕ) : Tendsto (fun t => F t n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [F]
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have c : ContinuousAt (fun t : ℝ => F t n) 0 := by
      dsimp [F]
      fun_prop (disch := positivity)
    simpa [F] using c.tendsto.mono_left nhdsWithin_le_nhds
  have bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, ‖F t n‖ ≤ B n := by
    filter_upwards [self_mem_nhdsWithin, ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with t ht ht1 n
    change 0 < t at ht
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [F,B]
    have npos : (0 : ℝ) < n := by exact_mod_cast hn
    have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have pos := residueClass_nonneg a n
    have dn : 0 < (n : ℝ) ^ (1 + t) := Real.rpow_pos_of_pos npos _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F t n from mul_nonneg ht.le (div_nonneg pos dn.le))]
    dsimp [F,B]
    by_cases hp : n.Prime
    · simp only [hp, if_true, true_and, zero_div, zero_add]
      by_cases ha : (n : ZMod q) = a
      · simp only [ha, if_true]
        have hval : residueClass a n = Real.log n := by
          simp [residueClass, ha, vonMangoldt_apply_prime hp]
        rw [hval, Real.rpow_add npos, Real.rpow_one]
        have hlog := (le_div_iff₀ ht).mp (Real.log_le_rpow_div npos.le ht)
        apply (le_div_iff₀ npos).2
        field_simp
        nlinarith
      · simp [residueClass, ha]
    · simp only [hp, if_false, false_and, add_zero]
      have hden : (n : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
             _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      exact (mul_le_of_le_one_left (div_nonneg pos dn.le) ht1.le).trans
        (div_le_div_of_nonneg_left pos npos hden)
  have tends : Tendsto (fun t => ∑' n, F t n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) sumB point bound
  obtain ⟨C, lower⟩ := LSeries_residueClass_lower_bound unit
  have limit : Tendsto (fun t : ℝ => (∑' n, F t n) + C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tends.add (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 (C * 0)))
  have lower' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (q.totient : ℝ)⁻¹ ≤ (∑' n, F t n) + C * t := by
    filter_upwards [self_mem_nhdsWithin, ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with t ht ht1
    change 0 < t at ht
    have h := lower (show 1 + t ∈ Set.Ioc (1 : ℝ) 2 from ⟨by linarith, by linarith⟩)
    rw [add_sub_cancel_left] at h
    dsimp [F]
    rw [tsum_mul_left]
    have h' := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp h)
    linarith
  have impossible := ge_of_tendsto limit lower'
  exact (not_le_of_gt (inv_pos.mpr (show 0 < (q.totient : ℝ) by exact_mod_cast q.totient.pos_of_neZero))) impossible

end QuadraticCounts

namespace QuadraticCounts
open Finset

/-- Finite sets of sufficiently large split primes have arbitrarily large
reciprocal mass. Removing a prescribed initial segment costs only a finite sum. -/
theorem prime_block (lo d : ℕ) : ∃ S : Finset ℕ,
    (∀ p ∈ S, lo ≤ p ∧ p.Prime ∧ (p : ZMod 4) = 1) ∧
    (d : ℝ) ≤ ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let f (p : ℕ) : ℝ := if p.Prime ∧ (p : ZMod 4) = 1 then 1 / (p : ℝ) else 0
  have pos (p) : 0 ≤ f p := by dsimp [f]; split <;> positivity
  by_contra! none
  apply reciprocal_divergence (1 : ZMod 4) isUnit_one
  change Summable f
  apply summable_of_sum_le pos (c := (∑ p ∈ range lo, f p) + d)
  intro V
  let high := V.filter fun p => lo ≤ p ∧ p.Prime ∧ (p : ZMod 4) = 1
  have prop (p) (hp : p ∈ high) := (mem_filter.mp hp).2
  have highSmall := (none high (fun p hp => prop p hp)).le
  calc
    (∑ p ∈ V, f p) = ∑ p ∈ V.filter (fun p : ℕ => p.Prime ∧ (p : ZMod 4) = 1), f p := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : p.Prime ∧ (p : ZMod 4) = 1 <;> simp [f,h]
    _ ≤ ∑ p ∈ range lo ∪ high, f p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hv,h⟩ := mem_filter.mp hp
        by_cases hl : p < lo
        · exact mem_union_left _ (mem_range.mpr hl)
        · exact mem_union_right _ (mem_filter.mpr ⟨hv,by omega,h⟩)
      · intro p _ _; exact pos p
    _ ≤ (∑ p ∈ range lo, f p) + ∑ p ∈ high, f p  := by
      rw [sum_union (disjoint_left.mpr (fun p hp hh => (not_lt_of_ge (prop p hh).1) (mem_range.mp hp)))]
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ = ∑ p ∈ high, 1 / (p : ℝ) := sum_congr rfl fun p hp => if_pos (prop p hp).2
        _ ≤ _ := highSmall

/-- Elementary form of the product estimate for a one-residue sieve. -/
theorem sieve_ratio (S : Finset ℕ) (positive : ∀ p ∈ S, 0 < p) :
    (1 + ∑ p ∈ S, 1 / (p : ℝ)) * (∏ p ∈ S, ((p-1 : ℕ) : ℝ)) ≤ ∏ p ∈ S, (p : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q V hq ih =>
    have qp := positive q (mem_insert_self ..)
    have qpos : 0 < (q : ℝ) := by exact_mod_cast qp
    have qone : 1 ≤ q := qp
    have h := ih (fun p hp => positive p (mem_insert_of_mem hp))
    let s : ℝ := ∑ p ∈ V, 1 / (p : ℝ)
    have sp : 0 ≤ s := by dsimp [s]; positivity
    have qt : 1 / (q : ℝ) * q = 1 := one_div_mul_cancel qpos.ne'
    have factor : (1 + (1 / (q : ℝ) + s)) * (q-1) ≤ q * (1+s) := by
      have := one_div_pos.mpr qpos
      nlinarith
    simp only [sum_insert hq, prod_insert hq, Nat.cast_sub qone, Nat.cast_one]
    calc
      _ = ((1 + (1 / (q : ℝ) + s)) * (q-1)) * (∏ p ∈ V, ((p-1 : ℕ) : ℝ)) := by dsimp [s]; ring
      _ ≤ (q * (1+s)) * _ := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = q * ((1+s) * _) := mul_assoc .. 
      _ ≤ _ := mul_le_mul_of_nonneg_left h qpos.le

/-- The simultaneous avoidance of one specified residue at each prime occupies
at most the product of the numbers of allowed residues. -/
theorem avoidance_modulus (r : ℕ → ℕ) (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) :
    ∃ bad : Finset (ZMod (∏ p ∈ S, p)), bad.card = (∏ p ∈ S, (p-1)) ∧
      ∀ n : ℕ, (∀ p ∈ S, (n : ZMod p) ≠ (r p : ZMod p)) → (n : ZMod (∏ p ∈ S, p)) ∈ bad := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨univ, by simp, fun _ _ => mem_univ _⟩
  | @insert p V hp ih =>
    have pp := prime p (mem_insert_self ..)
    have sub q hq := prime q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ V, q) := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes pp (sub q hq)).2 (fun e => hp (e ▸ hq)))
    obtain ⟨old,card,cover⟩ := ih sub
    letI : NeZero p := ⟨pp.ne_zero⟩
    let other := ({(r p : ZMod p)} : Finset (ZMod p))ᶜ
    have oth : other.card = p-1 := by simp [other,card_compl,ZMod.card]
    let e := ZMod.chineseRemainder cop
    rw [prod_insert hp,prod_insert hp]
    refine ⟨(other ×ˢ old).map e.symm.toEquiv.toEmbedding,by simp [oth,card],?_⟩
    intro n miss
    apply mem_map.mpr
    refine ⟨((n : ZMod p),(n : ZMod (∏ q ∈ V, q))),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · simpa [other] using miss p (mem_insert_self ..)
    · exact cover n (fun q hq => miss q (mem_insert_of_mem hq))
    · change e.symm _ = _
      apply e.injective
      rw [e.apply_symm_apply,map_natCast]
      rfl

end QuadraticCounts

namespace QuadraticCounts
open Finset

/-- Count residues by pairing the residue with the quotient. -/
theorem periodic_count {M : ℕ} (bad : Finset (ZMod M)) (X : ℕ) :
    ((range X).filter (fun n : ℕ => (n : ZMod M) ∈ bad)).card ≤ bad.card * (X/M+1) := by
  classical
  let code (n : ℕ) := ((n : ZMod M), n/M)
  have unique : Function.Injective code := by
    intro a b eq
    have E := (ZMod.natCast_eq_natCast_iff a b M).mp (congrArg Prod.fst eq)
    have Q : a/M=b/M := congrArg Prod.snd eq
    change a%M=b%M at E
    have A := Nat.mod_add_div a M
    have B := Nat.mod_add_div b M
    rw [Q,E] at A
    omega
  let box := bad ×ˢ (range (X/M+1))
  have small : ((range X).filter (fun n : ℕ => (n : ZMod M) ∈ bad)).map (⟨code,unique⟩ : ℕ ↪ _) ⊆ box := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_map.mp ht
    obtain ⟨hx,hb⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨hb,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hx).le))⟩
  simpa only [box,card_map,card_product,card_range] using card_le_card small

/-- In a suitable block of large primes, the set missing every marked residue
has upper density at most 1/d for any prescribed d. -/
theorem few_misses (r : ℕ → ℕ) (lo d : ℕ) : ∃ S : Finset ℕ, ∃ B : ℕ,
    (∀ p ∈ S, lo ≤ p ∧ p.Prime ∧ (p : ZMod 4) = 1) ∧ ∀ X : ℕ,
    d * ((range X).filter (fun n : ℕ => ∀ p ∈ S, (n : ZMod p) ≠ (r p : ZMod p))).card ≤ X+B := by
  classical
  obtain ⟨S,prop,mass⟩ := prime_block lo d
  obtain ⟨bad,card,cover⟩ := avoidance_modulus r S (fun p hp => (prop p hp).2.1)
  let M := ∏ p ∈ S, p
  have ratio : d * bad.card ≤ M := by
    rw [card]
    have estimate := sieve_ratio S (fun p hp => (prop p hp).2.1.pos)
    have h : (d : ℝ) ≤ 1 + ∑ p ∈ S, 1 / (p : ℝ) := by linarith
    have bound := (mul_le_mul_of_nonneg_right h (show 0 ≤ ∏ p ∈ S, ((p-1 : ℕ) : ℝ) by positivity)).trans estimate
    dsimp [M]
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; exact bound)
  refine ⟨S,d*bad.card,prop,fun X => ?_⟩
  have sub : (range X).filter (fun n : ℕ => ∀ p ∈ S, (n : ZMod p) ≠ (r p : ZMod p)) ⊆
      (range X).filter (fun n : ℕ => (n : ZMod M) ∈ bad) := by
    intro n hn
    obtain ⟨hx,miss⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hx,cover n miss⟩
  calc
    _ ≤ d * (bad.card * (X/M + 1)) := Nat.mul_le_mul_left d ((card_le_card sub).trans (periodic_count bad X))
    _ = d*bad.card*(X/M)+d*bad.card := by ring
    _ ≤ M*(X/M)+d*bad.card := Nat.add_le_add_right (Nat.mul_le_mul_right _ ratio) _
    _ ≤ _ := Nat.add_le_add_right (by simpa [mul_comm] using Nat.div_mul_le_self X M) _

/-- Simultaneously collect t hits with disjoint prime blocks. The exceptions
are bounded by a union of the previous failures and the new missed block. -/
theorem few_hits (r : ℕ → ℕ) (t d : ℕ) : ∃ S : Finset ℕ, ∃ B : ℕ,
    (∀ p ∈ S, p.Prime ∧ (p : ZMod 4) = 1) ∧ ∀ X : ℕ, d *
    ((range X).filter (fun n : ℕ => (S.filter (fun p : ℕ => (n : ZMod p) = (r p : ZMod p))).card < t)).card ≤ X+B := by
  classical
  induction t generalizing d with
  | zero => exact ⟨∅,0,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨S,B,old,oldCount⟩ := ih (2*d)
    obtain ⟨V,C,new,newCount⟩ := few_misses r (S.sup id+1) (2*d)
    refine ⟨S∪V,B+C,?_,fun X => ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h|h
      · exact old p h
      · exact (new p h).2
    let hit (n p : ℕ) := (n : ZMod p) = (r p : ZMod p)
    let A := (range X).filter (fun n => ((S∪V).filter (hit n)).card < t+1)
    let L := (range X).filter (fun n => (S.filter (hit n)).card < t)
    let R := (range X).filter (fun n => ∀ p ∈ V, ¬hit n p)
    have subset : A ⊆ L∪R := by
      intro n hn
      obtain ⟨hx,bound⟩ := mem_filter.mp hn
      by_cases hl : (S.filter (hit n)).card < t
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
      apply mem_union_right _ (mem_filter.mpr ⟨hx,?_⟩)
      intro p hp hhit
      have notin : p ∉ S := fun hs => by
        have le : p ≤ S.sup id := le_sup (f:=id) hs
        have := (new p hp).1
        omega
      have sub : insert p (S.filter (hit n)) ⊆ (S∪V).filter (hit n) := by
        intro q hq
        rcases mem_insert.mp hq with rfl|hs
        · exact mem_filter.mpr ⟨mem_union_right _ hp,hhit⟩
        · obtain ⟨hs,h⟩ := mem_filter.mp hs
          exact mem_filter.mpr ⟨mem_union_left _ hs,h⟩
      have hc := card_le_card sub
      rw [card_insert_of_notMem (fun h => notin (mem_filter.mp h).1)] at hc
      omega
    have cnt : A.card ≤ L.card+R.card := (card_le_card subset).trans (card_union_le ..)
    have left : 2*d*L.card ≤ X+B := oldCount X
    have right : 2*d*R.card ≤ X+C := newCount X
    change d*A.card ≤ X+(B+C)
    have both := Nat.mul_le_mul_left d cnt
    nlinarith

end QuadraticCounts

namespace QuadraticCounts
open Finset OMA.S_oeis_a361197

/-- Pick a marked class for each prime congruent to one modulo four. Each
mark is the second square in a two-square representation of that prime. -/
theorem marks_exist : ∃ r : ℕ → ℕ, ∀ p : ℕ, p.Prime → (p : ZMod 4) = 1 →
    ∃ x y : ℕ, x^2 + y^2 = p ∧ y^2 = r p ∧ r p < p := by
  classical
  have each (p : ℕ) : ∃ u : ℕ, p.Prime → (p : ZMod 4) = 1 →
      ∃ x y : ℕ, x^2 + y^2 = p ∧ y^2 = u ∧ u < p := by
    by_cases h : p.Prime ∧ (p : ZMod 4) = 1
    · letI : Fact p.Prime := ⟨h.1⟩
      have mod := congrArg ZMod.val h.2
      rw [ZMod.val_natCast] at mod
      have four : p%4 = 1 := mod
      obtain ⟨x,y,eq⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      rcases x.eq_zero_or_pos with rfl|hx
      · exact ⟨0, fun _ _ => ⟨y,0,by simpa [add_comm] using eq,rfl,h.1.pos⟩⟩
      · exact ⟨y^2, fun _ _ => ⟨x,y,eq,rfl,by nlinarith [pow_pos hx 2]⟩⟩
    · exact ⟨0,fun hp he => (h ⟨hp,he⟩).elim⟩
  choose r hr using each
  exact ⟨r,hr⟩

/-- When n is large compared to the denominators, floor(n/p) separates them. -/
theorem quotient_separates {p q n m : ℕ} (pp : 0 < p) (pq : p < q) (qm : q ≤ m)
    (large : (m+1)^2 ≤ n) : n/q < n/p := by
  have kp : m+1 ≤ n/q := (Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left _ (show q ≤ m+1 by omega)).trans (by simpa [pow_two] using large))
  have rem := Nat.mod_lt n pp
  have div := Nat.mod_add_div n p
  have base := Nat.div_mul_le_self n q
  by_contra! contrary
  have cmp : p * (n/p) + n%p < q*(n/q) := calc
    _ ≤ p*(n/q)+n%p := Nat.add_le_add_right (Nat.mul_le_mul_left p contrary) _
    _ < p*(n/q)+n/q := by omega
    _ = (p+1)*(n/q) := by ring
    _ ≤ q*(n/q) := Nat.mul_le_mul_right _ pq
  rw [mul_comm q] at cmp
  omega

/-- Each hit yields a different solvable k for sufficiently large n. -/
theorem hits_le_count (r : ℕ → ℕ)
    (marks : ∀ p : ℕ, p.Prime → (p : ZMod 4) = 1 →
      ∃ x y : ℕ, x^2+y^2=p ∧ y^2=r p ∧ r p<p)
    (S : Finset ℕ) (prop : ∀ p ∈ S, p.Prime ∧ (p : ZMod 4) = 1)
    (n : ℕ) (large : (S.sup id+1)^2 ≤ n) :
    (S.filter (fun p : ℕ => (n : ZMod p) = (r p : ZMod p))).card ≤ a n := by
  classical
  apply card_le_card_of_injOn (fun p => n/p)
  · intro p hp
    obtain ⟨hs,hit⟩ := mem_filter.mp hp
    obtain ⟨prime,split⟩ := prop p hs
    obtain ⟨x,y,eq,ry,rp⟩ := marks p prime split
    have pb : p ≤ S.sup id := le_sup (f:=id) hs
    have small : p ≤ n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (S.sup id+1)]
    have mod := (ZMod.natCast_eq_natCast_iff ..).mp hit
    change n%p=r p%p at mod
    rw [Nat.mod_eq_of_lt rp] at mod
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le prime.pos).mpr (by simpa),Nat.div_le_self ..⟩,?_⟩
    refine ⟨x,y,?_⟩
    calc
      _ = n/p * (x^2+y^2)+y^2 := by ring
      _ = n := by rw [eq,ry,← mod]; simpa [mul_comm,add_comm] using Nat.mod_add_div n p
  · intro p hp q hq eq
    have pS := (mem_filter.mp hp).1
    have qS := (mem_filter.mp hq).1
    rcases lt_trichotomy p q with lt|same|gt
    · exact ((quotient_separates (prop p pS).1.pos lt (le_sup (f:=id) qS) large).ne eq.symm).elim
    · exact same
    · exact ((quotient_separates (prop q qS).1.pos gt (le_sup (f:=id) pS) large).ne eq).elim

/-- For each bound t, solutions with a(n) ≤ t occupy an arbitrarily small
proportion once an additive constant is discounted. -/
theorem bounded_count (t d : ℕ) : ∃ B : ℕ, ∀ X : ℕ,
    d*((range X).filter (fun n => a n ≤ t)).card ≤ X+B := by
  classical
  obtain ⟨r,marks⟩ := marks_exist
  obtain ⟨S,B,prop,estimate⟩ := few_hits r (t+1) d
  let C := (S.sup id+1)^2
  refine ⟨d*C+B,fun X => ?_⟩
  let bad := (range X).filter (fun n : ℕ => (S.filter (fun p : ℕ => (n : ZMod p) = (r p : ZMod p))).card < t+1)
  have sub : (range X).filter (fun n => a n ≤ t) ⊆ range C ∪ bad := by
    intro n hn
    obtain ⟨hx,hsmall⟩ := mem_filter.mp hn
    by_cases h : n < C
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, Nat.lt_succ_of_le ((hits_le_count r marks S prop n (by omega)).trans hsmall)⟩)
  have cardBound := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at cardBound
  have count : d*bad.card ≤ X+B := estimate X
  have scaled := Nat.mul_le_mul_left d cardBound
  nlinarith

/-- Almost all positive integers satisfy more than t of the equations, for
each fixed t. In particular the conjectural exact-two indices have density zero. -/
theorem bounded_density_zero (t : ℕ) : Filter.Tendsto (fun X : ℕ =>
    ((((range X).filter (fun n => a n ≤ t)).card : ℝ)/(X : ℝ))) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨d,hd⟩ := exists_nat_gt (2/ε)
  obtain ⟨B,bound⟩ := bounded_count t d
  refine ⟨max 1 B,fun X hx => ?_⟩
  have xpos : (0 : ℝ) < X := by exact_mod_cast (le_max_left ..).trans hx
  have dpos : (0 : ℝ) < d := (div_pos (by norm_num) he).trans hd
  have K : (d : ℝ)*(((range X).filter (fun n => a n ≤ t)).card : ℝ) ≤ 2*X := by
    exact_mod_cast (bound X).trans (show X+B ≤ 2*X by have := (le_max_right ..).trans hx; omega)
  have two : 2 < (d : ℝ)*ε := (div_lt_iff₀ he).mp hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xpos).mpr
  apply lt_of_mul_lt_mul_left (a := (d : ℝ)) _ dpos.le
  exact K.trans_lt (by linarith [mul_lt_mul_of_pos_right two xpos])

end QuadraticCounts

namespace QuadraticCounts
open Finset OMA.S_oeis_a361197

theorem endpoints_only {n : ℕ} (large : 2 ≤ n) : a n = 2 ↔
    ∀ k : ℕ, 0 < k → k+1 < n → ¬Solvable n k := by
  classical
  let C := (Icc 1 n).filter (fun k => Solvable n k)
  have inj : n-1 ≠ n := by omega
  have count : ({n-1,n} : Finset ℕ).card = 2 := by simp [inj]
  have sub : ({n-1,n} : Finset ℕ) ⊆ C := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,0,1,by simp; omega⟩
    · have := mem_singleton.mp hk
      subst k
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,1,0,by simp⟩
  change C.card = 2 ↔ _
  constructor
  · intro hc k pos lt sol
    have eq := eq_of_subset_of_card_le sub (show C.card ≤ ({n-1,n} : Finset ℕ).card by omega)
    have hm : k ∈ C := mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,by omega⟩,sol⟩
    rw [← eq,mem_insert,mem_singleton] at hm
    omega
  · intro none
    have rev : C ⊆ ({n-1,n} : Finset ℕ) := by
      intro k hk
      obtain ⟨hk,sol⟩ := mem_filter.mp hk
      obtain ⟨pos,lt⟩ := mem_Icc.mp hk
      rw [mem_insert,mem_singleton]
      by_contra! h
      exact none k pos (by omega) sol
    rw [Subset.antisymm rev sub,count]

/-- Beyond n=2, an exact minimum forces n to be even and squarefree. -/
theorem minimum_conditions {n : ℕ} (large : 3 ≤ n) (least : a n = 2) : 2 ∣ n ∧ Squarefree n := by
  have none := (endpoints_only (by omega : 2 ≤ n)).mp least
  constructor
  · by_contra odd
    have hmod : n%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using odd
    apply none (n/2) (by omega) (by omega)
    exact ⟨1,1,by simp; omega⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro p prime ⟨k,h⟩
    have pl := prime.two_le
    have mul4 : 4 ≤ p*p := by nlinarith [Nat.mul_le_mul pl pl]
    have kp : 0 < k := by
      by_contra! z
      have zero : k = 0 := by omega
      rw [zero,mul_zero] at h
      omega
    have sm : k+1 < n := by nlinarith [Nat.mul_le_mul_right k mul4]
    exact none k kp sm ⟨p,0,by simpa [pow_two,mul_comm,mul_assoc] using h.symm⟩

/-- For squarefree n the positive-coordinate obstructions have an exact
congruence description; the coordinate axes yield only the two endpoints. -/
theorem minimum_iff {n : ℕ} (large : 3 ≤ n) : a n = 2 ↔
    2 ∣ n ∧ Squarefree n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x^2+y^2 ≤ n →
      n%(x^2+y^2) ≠ y^2 := by
  constructor
  · intro least
    obtain ⟨ev,sf⟩ := minimum_conditions large least
    refine ⟨ev,sf,?_⟩
    intro x y xp yp le eq
    let d := x^2+y^2
    have dp : 0 < d := by dsimp [d]; positivity
    let k := n/d
    have kp : 0 < k := Nat.div_pos le dp
    have reconstruct : y^2+d*k = n := by
      have z := Nat.mod_add_div n d
      change n%d=y^2 at eq
      rw [eq] at z
      exact z
    have x1 : 1 ≤ x^2 := pow_pos xp 2
    have y1 : 1 ≤ y^2 := pow_pos yp 2
    have d2 : 2 ≤ d := by dsimp [d]; omega
    have small : k+1 < n := by nlinarith [Nat.mul_le_mul_right k d2]
    apply (endpoints_only (by omega : 2 ≤ n)).mp least k kp small
    exact ⟨x,y,by dsimp [d] at reconstruct; nlinarith⟩
  · rintro ⟨_,sf,avoid⟩
    apply (endpoints_only (by omega : 2 ≤ n)).mpr
    rintro k kp small ⟨x,y,eq⟩
    rcases x.eq_zero_or_pos with rfl|xp
    · have div : y*y ∣ n := ⟨k+1, by simpa [pow_two,mul_comm,mul_assoc] using eq.symm⟩
      have := Nat.isUnit_iff.mp (sf y div)
      subst y
      simp at eq
      omega
    rcases y.eq_zero_or_pos with rfl|yp
    · have div : x*x ∣ n := ⟨k, by simpa [pow_two,mul_comm,mul_assoc] using eq.symm⟩
      have := Nat.isUnit_iff.mp (sf x div)
      subst x
      simp at eq
      omega
    have form : n = y^2+(x^2+y^2)*k := by nlinarith
    have lt : y^2 < x^2+y^2 := by have := pow_pos xp 2; omega
    have le : x^2+y^2 ≤ n := by nlinarith [Nat.mul_le_mul_left (x^2+y^2) kp]
    apply avoid x y xp yp le
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

end QuadraticCounts

namespace QuadraticCounts

/-- A primorial past a sufficiently large prime survives every prescribed
finite cutoff. A divisor p of x²+y² must divide y² at a forbidden residue.
It then divides x and y, forcing p² to divide the squarefree primorial. -/
theorem finite_cutoffs (B Q : ℕ) : ∃ n : ℕ, B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧
    ∀ x y : ℕ, 0 < x → 0 < y → x^2+y^2 ≤ Q → n%(x^2+y^2) ≠ y^2 := by
  obtain ⟨P,big,prime⟩ := Nat.exists_infinite_primes (max (max (B+1) Q) 3)
  have pb : B+1 ≤ P := (le_max_left ..).trans ((le_max_left ..).trans big)
  have pq : Q ≤ P := (le_max_right ..).trans ((le_max_left ..).trans big)
  have p3 : 3 ≤ P := (le_max_right ..).trans big
  let n := primorial P
  have sf : Squarefree n := squarefree_primorial P
  have lower : P ≤ n := Nat.le_of_dvd (primorial_pos P) prime.dvd_primorial
  refine ⟨n,by omega,by omega,Nat.prime_two.dvd_primorial_iff.mpr (by omega),sf,?_⟩
  intro x y xp yp limit hit
  let d := x^2+y^2
  have d2 : 2 ≤ d := by dsimp [d]; have := pow_pos xp 2; have := pow_pos yp 2; omega
  let p := d.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ d := Nat.minFac_dvd _
  have pn : p ∣ n := pp.dvd_primorial_iff.mpr ((Nat.le_of_dvd (by omega : 0<d) pd).trans (limit.trans pq))
  have form : y^2 + d*(n/d) = n := by
    have h := Nat.mod_add_div n d
    change n%d=y^2 at hit
    rwa [hit] at h
  have sumDiv : p ∣ y^2 + d*(n/d) := by rw [form]; exact pn
  have py2 : p ∣ y^2 := (Nat.dvd_add_iff_left (pd.trans (dvd_mul_right d (n/d)))).mpr sumDiv
  have px2 : p ∣ x^2 := (Nat.dvd_add_iff_left py2).mpr pd
  have both : p*p ∣ d := dvd_add (by simpa [pow_two] using pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow px2) 2)
      (by simpa [pow_two] using pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow py2) 2)
  have sq : p*p ∣ n := by
    rw [← form]
    exact dvd_add (by simpa [pow_two] using pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow py2) 2)
      (both.trans (dvd_mul_right ..))
  exact pp.ne_one (Nat.isUnit_iff.mp (sf p sq))

end QuadraticCounts

namespace OMA.R_oeis_a361197_R1
open QuadraticCounts OMA.S_oeis_a361197

/-- Every finite congruence sieve has survivors above any lower bound. -/
def H1 : Prop := ∀ B Q : ℕ, ∃ n : ℕ, B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧
  ∀ x y : ℕ, 0 < x → 0 < y → x^2+y^2 ≤ Q → n%(x^2+y^2) ≠ y^2

/-- For each lower bound there is a cutoff reaching its least surviving
even squarefree integer. This quantitative assertion is the remaining step. -/
def H2 : Prop := ∀ B : ℕ, ∃ Q : ℕ, sInf {n : ℕ | B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧
  ∀ x y : ℕ, 0 < x → 0 < y → x^2+y^2 ≤ Q → n%(x^2+y^2) ≠ y^2} ≤ Q

theorem all_finite_sieves : H1 := finite_cutoffs

theorem necessary (h : type_of% @OMA.S_oeis_a361197.main) : H1 ∧ H2 := by
  refine ⟨all_finite_sieves,fun B => ?_⟩
  obtain ⟨n,hn,large⟩ := h.exists_gt (max B 3)
  have n3 : 3 ≤ n := by have := le_max_right B 3; omega
  have b : B < n := (le_max_left ..).trans_lt large
  obtain ⟨even,sf,avoid⟩ := (minimum_iff n3).mp hn.2
  exact ⟨n,Nat.sInf_le (show B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧ _ from ⟨b,n3,even,sf,avoid⟩)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361197.main := by
  intro inhabited reaches
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨Q,bound⟩ := reaches B
  let S := {n : ℕ | B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧
    ∀ x y : ℕ, 0 < x → 0 < y → x^2+y^2 ≤ Q → n%(x^2+y^2) ≠ y^2}
  have existsS : S.Nonempty := inhabited B Q
  obtain ⟨b,n3,even,sf,avoid⟩ := Nat.sInf_mem existsS
  change sInf S ≤ Q at bound
  refine ⟨sInf S,⟨by omega,(minimum_iff n3).mpr ⟨even,sf,?_⟩⟩,b⟩
  intro x y xp yp le
  exact avoid x y xp yp (le.trans bound)

end OMA.R_oeis_a361197_R1
